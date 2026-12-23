import Canon.Lemmas.InfinityCat.ColimitSkeleta.Chain
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Skeleta

/-!
# Colimits of unions of shapes

An increasing sequence of shapes whose diagrams have colimits in a quasicategory gives a spine of
edges between these colimits.  The slice under the union and the slice under the spine receive
trivial fibrations from one limit of slices, so the union has a colimit as soon as the spine has
one (Lurie, *Higher topos theory*, proof of Proposition 4.4.3.2 and Corollary 4.2.3.10).

## Main results

* `InfinityCat.spine`, `InfinityCat.exists_spine`: the spine of a sequence of edges and the slice
  under it.
* `InfinityCat.chain.exists_trivialFibration_union`,
  `InfinityCat.chain.exists_trivialFibration_spine`: the two comparisons.
* `InfinityCat.exists_isStronglyInitial_of_sequence`: the theorem.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open altSlice

variable {C : SSet.{u}}

/-- Postcompositions with equal maps are equal. -/
theorem altSlice.postcomp_congr {K D : SSet.{u}} {F F' : C ⟶ D} (e : F = F') {p : K ⟶ C}
    {p' : K ⟶ D} (hp : p ≫ F = p') : postcomp F hp = postcomp F' (e ▸ hp) := by
  subst e
  rfl

namespace spine

/-- The edges of the spine, before they are joined. -/
abbrev edges : ℕ → SSet.{u} := fun _ => Δ[1]

/-- The joints of the spine. -/
abbrev points : ℕ → SSet.{u} := fun _ => Δ[0]

/-- A joint as the end of the edge before it. -/
noncomputable abbrev tgt : ∐ points.{u} ⟶ ∐ edges :=
  Limits.Sigma.desc fun n => intervalOne ≫ Sigma.ι edges.{u} n

/-- A joint as the start of the edge after it. -/
noncomputable abbrev src : ∐ points.{u} ⟶ ∐ edges :=
  Limits.Sigma.desc fun n => intervalZero ≫ Sigma.ι edges.{u} (n + 1)

end spine

/-- The graph of a sequence of composable edges. -/
noncomputable abbrev spine : SSet.{u} := coequalizer spine.tgt.{u} spine.src.{u}

/-- The edges of the spine. -/
noncomputable abbrev spineIncl (n : ℕ) : (Δ[1] : SSet.{u}) ⟶ spine :=
  Sigma.ι spine.edges.{u} n ≫ coequalizer.π spine.tgt.{u} spine.src.{u}

/-- The spine is small. -/
instance small_spine (m : SimplexCategoryᵒᵖ) : Small.{w} (spine.{u}.obj m) :=
  have := small_sigma.{w} spine.edges.{u} m (J := ℕ)
  small_of_surjective ((epi_iff_surjective ((coequalizer.π spine.tgt.{u} spine.src.{u}).app m)).1
    inferInstance)

/-- The spine is a graph. -/
instance hasDimensionLT_spine : spine.{u}.HasDimensionLT 2 :=
  have : (∐ spine.edges.{u}).HasDimensionLT 2 :=
    hasDimensionLT_of_isColimit (coproductIsCoproduct _) fun _ => by
      dsimp [spine.edges]
      infer_instance
  hasDimensionLT_of_epi (coequalizer.π spine.tgt.{u} spine.src.{u}) 2

/-- Maps out of the spine are determined by the edges. -/
theorem spine_hom_ext {f g : spine ⟶ C} (h : ∀ n, spineIncl n ≫ f = spineIncl n ≫ g) : f = g :=
  coequalizer.hom_ext (Sigma.hom_ext _ _ fun n => by simpa only [spineIncl, Category.assoc] using h n)

/-- The edges of the spine are composable. -/
theorem intervalZero_spineIncl (n : ℕ) :
    intervalZero.{u} ≫ spineIncl (n + 1) = intervalOne ≫ spineIncl n := by
  have h := Sigma.ι spine.points.{u} n ≫= coequalizer.condition spine.tgt.{u} spine.src.{u}
  simp only [spine.tgt, spine.src, Sigma.ι_desc_assoc, Category.assoc] at h
  simp only [spineIncl]
  exact h.symm

/-- A sequence of composable edges extends to the spine, and the slice under it consists of the
compatible families of cocones on the edges. -/
theorem exists_spine (σ : ℕ → ((Δ[1] : SSet.{u}) ⟶ C)) (b : ℕ → ((Δ[0] : SSet.{u}) ⟶ C))
    (h₁ : ∀ n, intervalOne ≫ σ n = b (n + 1)) (h₀ : ∀ n, intervalZero ≫ σ n = b n) :
    ∃ (ρ : spine ⟶ C) (hι : ∀ n, spineIncl n ≫ ρ = σ n),
      (∀ n, restrictTo (spineIncl (n + 1)) (hι _) ≫ restrictTo intervalZero (h₀ _) =
        restrictTo (spineIncl n) (hι n) ≫ restrictTo intervalOne (h₁ n)) ∧
      (∀ {Z : SSet.{u}} (y : ∀ n, Z ⟶ altSlice (σ n)),
        (∀ n, y (n + 1) ≫ restrictTo intervalZero (h₀ _) =
          y n ≫ restrictTo intervalOne (h₁ n)) →
        ∃ f : Z ⟶ altSlice ρ, ∀ n, f ≫ restrictTo (spineIncl n) (hι n) = y n) ∧
      ∀ {Z : SSet.{u}} (f g : Z ⟶ altSlice ρ),
        (∀ n, f ≫ restrictTo (spineIncl n) (hι n) = g ≫ restrictTo (spineIncl n) (hι n)) →
          f = g := by
  let ρ₁ : ∐ spine.edges.{u} ⟶ C := Sigma.desc σ
  have hρ₁ : ∀ n, Sigma.ι spine.edges.{u} n ≫ ρ₁ = σ n := fun n => Sigma.ι_desc σ n
  have heq : spine.tgt.{u} ≫ ρ₁ = spine.src.{u} ≫ ρ₁ := Sigma.hom_ext _ _ fun n => by
    simp only [spine.tgt, spine.src, Sigma.ι_desc_assoc, Category.assoc, hρ₁, h₀, h₁]
  let ρ : coequalizer spine.tgt.{u} spine.src.{u} ⟶ C := coequalizer.desc ρ₁ heq
  have hρ : coequalizer.π spine.tgt.{u} spine.src.{u} ≫ ρ = ρ₁ := coequalizer.π_desc _ _
  have hι : ∀ n, (Sigma.ι spine.edges.{u} n ≫ coequalizer.π spine.tgt.{u} spine.src.{u}) ≫ ρ = σ n := fun n => by
    rw [Category.assoc, hρ, hρ₁]
  have hcompat : ∀ n, restrictTo (spineIncl (n + 1)) (hι _) ≫ restrictTo intervalZero (h₀ _) =
      restrictTo (spineIncl n) (hι n) ≫ restrictTo intervalOne (h₁ n) := fun n => by
    rw [restrictTo_comp, restrictTo_comp]
    exact restrictTo_congr (intervalZero_spineIncl n) _
  -- cocones on the family of edges
  have ext₁ : ∀ {Z : SSet.{u}} (f g : Z ⟶ altSlice ρ₁),
      (∀ n, f ≫ restrictTo (Sigma.ι spine.edges.{u} n) (hρ₁ n) = g ≫ restrictTo (Sigma.ι spine.edges.{u} n) (hρ₁ n)) →
        f = g := fun f g h => by
    refine altSlice.glue_ext (coproductIsCoproduct spine.edges.{u}) ρ₁ f g ?_ fun ⟨n⟩ => ?_
    · simpa only [Category.assoc, restrictTo_forget] using congrArg (· ≫ forget _) (h 0)
    · have := congrArg (· ≫ restrictTo (𝟙 _)
        (show 𝟙 _ ≫ σ n = Sigma.ι spine.edges.{u} n ≫ ρ₁ by rw [Category.id_comp, hρ₁])) (h n)
      simp only [Category.assoc, restrictTo_comp] at this
      rw [restrictTo_congr (Category.id_comp (Sigma.ι spine.edges.{u} n))] at this
      exact this
  refine ⟨ρ, hι, hcompat, ?_, ?_⟩
  · intro Z y hy
    have hv : ∀ n, y n ≫ forget _ = y 0 ≫ forget _ := fun n => by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [← ih, ← restrictTo_forget intervalZero (h₀ (n + 1)), ← Category.assoc, hy,
          Category.assoc, restrictTo_forget]
    let a : ∀ j : Discrete ℕ, Z ⟶ altSlice ((Cofan.mk (∐ spine.edges.{u}) (Sigma.ι spine.edges.{u})).ι.app j ≫ ρ₁) := fun j =>
      y j.as ≫ restrictTo (𝟙 _) (by rw [Category.id_comp]; exact (hρ₁ j.as).symm)
    obtain ⟨g, hgv, hg⟩ := altSlice.exists_glue (coproductIsCoproduct spine.edges.{u}) ρ₁ (y 0 ≫ forget _) a
      (fun j => by rw [Category.assoc, restrictTo_forget, hv])
      (by
        rintro ⟨i⟩ ⟨j⟩ ⟨⟨(rfl : i = j)⟩⟩
        exact (congrArg _ (restrictTo_eq_id ((Discrete.functor spine.edges.{u}).map_id _) _)).trans
          (Category.comp_id _))
    have hg' : ∀ n, g ≫ restrictTo (Sigma.ι spine.edges.{u} n) (hρ₁ n) = y n := fun n => by
      have hn : 𝟙 _ ≫ Sigma.ι spine.edges.{u} n ≫ ρ₁ = σ n := by rw [Category.id_comp, hρ₁]
      refine (congrArg (g ≫ ·) (restrictTo_comp_eq (Sigma.ι spine.edges.{u} n) (𝟙 _)
        (Category.id_comp _) rfl hn).symm).trans ?_
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ restrictTo (𝟙 _) hn)
        (hg ⟨n⟩))).trans ?_
      refine (Category.assoc _ _ _).trans ((congrArg (y n ≫ ·)
        (restrictTo_comp_eq (𝟙 _) (𝟙 _) (Category.id_comp _) _ _)).trans ?_)
      exact (congrArg (y n ≫ ·) (restrictTo_eq_id rfl _)).trans (Category.comp_id _)
    have hπ : 𝟙 _ ≫ ρ₁ = coequalizer.π spine.tgt.{u} spine.src.{u} ≫ ρ := by rw [Category.id_comp, hρ]
    have htgt : spine.tgt.{u} ≫ ρ₁ = (spine.tgt.{u} ≫ coequalizer.π spine.tgt.{u} spine.src.{u}) ≫ ρ := by rw [Category.assoc, hρ]
    have hst : g ≫ restrictTo spine.tgt.{u} htgt = g ≫ restrictTo spine.src.{u} (heq.symm.trans htgt) := by
      refine altSlice.glue_ext (coproductIsCoproduct spine.points.{u}) _ _ _
        (by simp only [Category.assoc, restrictTo_forget]) fun ⟨n⟩ => ?_
      have hb : 𝟙 _ ≫ b (n + 1) = Sigma.ι spine.points.{u} n ≫ (spine.tgt.{u} ≫ coequalizer.π spine.tgt.{u} spine.src.{u}) ≫ ρ := by
        simp only [spine.tgt, Sigma.ι_desc_assoc, Category.assoc, hρ, hρ₁, h₁]
        exact Category.id_comp _
      have e := congrArg (· ≫ restrictTo (𝟙 _) hb) (hy n)
      simp only [← hg', Category.assoc, restrictTo_comp] at e
      have e₁ : Sigma.ι spine.points.{u} n ≫ spine.tgt.{u} = 𝟙 _ ≫ intervalOne ≫ Sigma.ι spine.edges.{u} n :=
        (Sigma.ι_desc _ n).trans (Category.id_comp _).symm
      have e₂ : Sigma.ι spine.points.{u} n ≫ spine.src.{u} = 𝟙 _ ≫ intervalZero ≫ Sigma.ι spine.edges.{u} (n + 1) :=
        (Sigma.ι_desc _ n).trans (Category.id_comp _).symm
      refine (Category.assoc _ _ _).trans ((congrArg (g ≫ ·)
        (restrictTo_comp_eq spine.tgt.{u} _ e₁ _ _)).trans (e.symm.trans ?_))
      exact ((Category.assoc _ _ _).trans (congrArg (g ≫ ·)
        (restrictTo_comp_eq spine.src.{u} _ e₂ _ _))).symm
    obtain ⟨f, -, hf⟩ := altSlice.exists_glue (coequalizerIsCoequalizer spine.tgt.{u} spine.src.{u}) ρ (y 0 ≫ forget _)
      (fun j => match j with
        | .zero => g ≫ restrictTo spine.tgt.{u} htgt
        | .one => g ≫ restrictTo (𝟙 _) hπ)
      (fun j => by cases j <;> rw [Category.assoc, restrictTo_forget, hgv])
      (by
        rintro i j (_ | _ | _)
        · dsimp only
          rw [Category.assoc, restrictTo_comp]
          exact congrArg _ (restrictTo_congr (Category.comp_id _) _)
        · dsimp only
          rw [Category.assoc, restrictTo_comp, hst]
          exact congrArg _ (restrictTo_congr (Category.comp_id _) _)
        · exact (congrArg _ (restrictTo_eq_id ((parallelPair spine.tgt.{u} spine.src.{u}).map_id _) _)).trans
            (Category.comp_id _))
    refine ⟨f, fun n => ?_⟩
    rw [← hg' n]
    have hn : Sigma.ι spine.edges.{u} n ≫ coequalizer.π spine.tgt.{u} spine.src.{u} ≫ ρ = σ n := by rw [hρ, hρ₁]
    refine (congrArg (f ≫ ·) (restrictTo_comp_eq (coequalizer.π spine.tgt.{u} spine.src.{u}) (Sigma.ι spine.edges.{u} n) rfl
      rfl hn).symm).trans ?_
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ restrictTo (Sigma.ι spine.edges.{u} n) hn)
      (hf WalkingParallelPair.one))).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (g ≫ ·)
      (restrictTo_comp_eq (𝟙 _) (Sigma.ι spine.edges.{u} n) (Category.comp_id _) hπ hn))
  · intro Z f g h
    have h' : f ≫ restrictTo (coequalizer.π spine.tgt.{u} spine.src.{u}) hρ =
        g ≫ restrictTo (coequalizer.π spine.tgt.{u} spine.src.{u}) hρ :=
      ext₁ _ _ fun n => by simpa only [Category.assoc, restrictTo_comp] using h n
    refine altSlice.glue_ext (coequalizerIsCoequalizer spine.tgt.{u} spine.src.{u}) ρ f g ?_ fun j => ?_
    · simpa only [Category.assoc, restrictTo_forget] using congrArg (· ≫ forget _) (h 0)
    · cases j
      · have := congrArg (· ≫ restrictTo spine.tgt.{u}
          (show spine.tgt.{u} ≫ ρ₁ = (spine.tgt.{u} ≫ coequalizer.π spine.tgt.{u} spine.src.{u}) ≫ ρ by rw [Category.assoc, hρ])) h'
        simp only [Category.assoc, restrictTo_comp] at this
        exact this
      · have := congrArg (· ≫ restrictTo (𝟙 _)
          (show 𝟙 _ ≫ ρ₁ = coequalizer.π spine.tgt.{u} spine.src.{u} ≫ ρ by rw [Category.id_comp, hρ])) h'
        simp only [Category.assoc, restrictTo_comp] at this
        rw [restrictTo_congr (Category.id_comp (coequalizer.π spine.tgt.{u} spine.src.{u}))] at this
        exact this

variable [Quasicategory C]

namespace chain

variable {F : ℕ ⥤ SSet.{u}} (c : Cocone F) (q : c.pt ⟶ C)

/-- The slice under one stage. -/
noncomputable abbrev stage (n : ℕ) : SSet.{u} := altSlice (c.ι.app n ≫ q)

/-- Restriction to the stage before. -/
noncomputable abbrev back (n : ℕ) : stage c q (n + 1) ⟶ stage c q n :=
  restrictTo (F.map (homOfLE n.le_succ)) (c.w_assoc _ q)

variable {c q} {cv : ∀ n, (stage c q n) _⦋0⦌} {e : ∀ n, (Δ[1] : SSet.{u}) ⟶ stage c q n}
  (he₀ : ∀ n, intervalZero ≫ e n = const (cv n))
  (he₁ : ∀ n, intervalOne ≫ e n = const (cv (n + 1)) ≫ back c q n)

/-- The cocones over one edge between colimits of stages. -/
noncomputable abbrev leg (n : ℕ) : SSet.{u} :=
  pullback (postcomp (back c q n)
      (rfl : (const (cv (n + 1)) : Δ[0] ⟶ stage c q (n + 1)) ≫ back c q n = _))
    (restrictTo intervalOne (he₁ n))

/-- The start of a cocone over an edge. -/
noncomputable abbrev legStart (n : ℕ) : leg he₁ n ⟶ altSlice (const (cv n) : Δ[0] ⟶ _) :=
  pullback.snd _ _ ≫ restrictTo intervalZero (he₀ n)

/-- The end of a cocone over an edge. -/
noncomputable abbrev legEnd (n : ℕ) : leg he₁ n ⟶ altSlice (const (cv (n + 1)) : Δ[0] ⟶ _) :=
  pullback.fst _ _

/-- A cocone over an edge, in `C`. -/
noncomputable abbrev legEdge (n : ℕ) : leg he₁ n ⟶ altSlice (e n ≫ forget _) :=
  pullback.snd _ _ ≫ postcomp (forget _) rfl

include he₁ in
omit [Quasicategory C] in
/-- The end of an edge in `C`. -/
theorem intervalOne_forget (n : ℕ) :
    intervalOne ≫ e n ≫ forget _ = const (cv (n + 1)) ≫ forget _ := by
  rw [reassoc_of% (he₁ n), restrictTo_forget]

include he₀ in
omit [Quasicategory C] in
/-- The start of an edge in `C`. -/
theorem intervalZero_forget (n : ℕ) :
    intervalZero ≫ e n ≫ forget _ = const (cv n) ≫ forget _ := by
  rw [reassoc_of% (he₀ n)]

omit [Quasicategory C] in
/-- The two ends of a cocone over an edge agree. -/
theorem legStart_forget (n : ℕ) :
    legStart he₀ he₁ n ≫ forget _ = (legEnd he₁ n ≫ forget _) ≫ back c q n := by
  simp only [Category.assoc, restrictTo_forget]
  rw [← postcomp_forget (back c q n)
      (rfl : (const (cv (n + 1)) : Δ[0] ⟶ stage c q (n + 1)) ≫ back c q n = _),
    pullback.condition_assoc, restrictTo_forget]

/-- A link of the chain over the union is a trivial fibration. -/
theorem trivialFibrations_link (n : ℕ) [Mono (F.map (homOfLE n.le_succ))]
    (hcv : ∀ n, IsStronglyInitial (cv n)) :
    trivialFibrations (pullback.lift (legStart he₀ he₁ n) (legEnd he₁ n ≫ forget _)
      (legStart_forget he₀ he₁ n) :
        leg he₁ n ⟶ pullback (forget (const (cv n) : Δ[0] ⟶ stage c q n)) (back c q n)) :=
  have := altSlice.quasicategory (c.ι.app n ≫ q)
  have := altSlice.quasicategory (c.ι.app (n + 1) ≫ q)
  trivialFibrations_of_comp
    (leftFibrations_leg_apex (leftFibrations_restrictTo _ _) (he₀ n) (he₁ n)
      (legStart_forget he₀ he₁ n))
    (MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u}).rlp)
      (IsPullback.of_hasPullback _ _) (HomInitial.trivialFibrations_forget (hcv n).isHomInitial))
    (by
      rw [pullback.lift_snd]
      exact MorphismProperty.comp_mem (W := (MorphismProperty.monomorphisms SSet.{u}).rlp) _ _
        (MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip
          (trivialFibrations_restrictTo_intervalOne (he₁ n)))
        (HomInitial.trivialFibrations_forget (hcv (n + 1)).isHomInitial))

omit [Quasicategory C] in
/-- A cocone on the union is determined by its restrictions to the later stages. -/
theorem ext_succ (hc : IsColimit c) {Z : SSet.{u}} (f g : Z ⟶ altSlice q)
    (h : ∀ n, f ≫ restrictTo (c.ι.app (n + 1)) (rfl : c.ι.app (n + 1) ≫ q = _) =
      g ≫ restrictTo (c.ι.app (n + 1)) rfl) : f = g :=
  altSlice.glue_ext hc q f g
    (by simpa only [Category.assoc, restrictTo_forget] using congrArg (· ≫ forget _) (h 0))
    fun n => by
      cases n with
      | zero =>
        have := congrArg (· ≫ back c q 0) (h 0)
        simp only [back, Category.assoc, restrictTo_comp] at this
        rwa [restrictTo_congr (c.w (homOfLE (Nat.le_succ 0)))] at this
      | succ n => exact h n

/-- The limit of the chain of cocones over the edges maps by a trivial fibration to
the slice under the union. -/
theorem exists_trivialFibration_union (hc : IsColimit c)
    (hmono : ∀ n : ℕ, Mono (F.map (homOfLE n.le_succ))) (hcv : ∀ n, IsStronglyInitial (cv n))
    {U : SSet.{u}} {π : ∀ n, U ⟶ leg he₁ n}
    (hU : ∀ n, π (n + 1) ≫ legStart he₀ he₁ (n + 1) = π n ≫ legEnd he₁ n)
    (glue : ∀ {Z : SSet.{u}} (y : ∀ n, Z ⟶ leg he₁ n),
      (∀ n, y (n + 1) ≫ legStart he₀ he₁ (n + 1) = y n ≫ legEnd he₁ n) →
        ∃ f : Z ⟶ U, ∀ n, f ≫ π n = y n)
    (ext : ∀ {Z : SSet.{u}} (f g : Z ⟶ U), (∀ n, f ≫ π n = g ≫ π n) → f = g) :
    ∃ Φ : U ⟶ altSlice q, trivialFibrations Φ ∧
      ∀ n, Φ ≫ restrictTo (c.ι.app (n + 1)) rfl = π n ≫ legEnd he₁ n ≫ forget _ := by
  obtain ⟨a, a_eq⟩ : ∃ a : ∀ n, U ⟶ stage c q n, ∀ n, a n = π n ≫ legStart he₀ he₁ n ≫ forget _ :=
    ⟨_, fun _ => rfl⟩
  have ha₁ : ∀ n, a (n + 1) = π n ≫ legEnd he₁ n ≫ forget _ := fun n =>
    (a_eq (n + 1)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun φ => φ ≫ forget _) (hU n)).trans (Category.assoc _ _ _)))
  have ha : ∀ n, a (n + 1) ≫ back c q n = a n := fun n => by
    rw [ha₁, a_eq, legStart_forget, Category.assoc, Category.assoc]
  have hmap : ∀ i k, a (i + k) ≫
      restrictTo (F.map (homOfLE (i.le_add_right k))) (c.w_assoc _ q) = a i := fun i k => by
    induction k with
    | zero =>
      exact (congrArg _ (restrictTo_eq_id (F.map_id i) _)).trans (Category.comp_id _)
    | succ k ih =>
      refine Eq.trans ?_ ih
      conv_rhs => rw [← ha (i + k)]
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine congrArg _ (Eq.symm (restrictTo_comp_eq _ _ ?_ _ _))
      rw [← F.map_comp]
      rfl
  have hv : ∀ n, a n ≫ forget _ = a 0 ≫ forget _ := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih, ← ha n, Category.assoc]
      exact congrArg _ (restrictTo_forget _ _).symm
  obtain ⟨Φ, -, hΦ⟩ := altSlice.exists_glue hc q (a 0 ≫ forget _) a hv (by
    intro i j f
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom f)
    exact hmap i k)
  have hforget : trivialFibrations (forget (const (cv 0) : Δ[0] ⟶ stage c q 0)) :=
    have := altSlice.quasicategory (c.ι.app 0 ≫ q)
    HomInitial.trivialFibrations_forget (hcv 0).isHomInitial
  have hΦ' : trivialFibrations Φ :=
    trivialFibrations_chainMap hU glue ext (φ := fun n => forget _) (a := back c q)
      (b := fun n => 𝟙 (stage c q (n + 1))) (ψ := fun n => legEnd he₁ n ≫ forget _)
      (legStart_forget he₀ he₁) (fun n => (Category.comp_id _).symm) hforget
      (fun n => have := hmono n; trivialFibrations_link he₀ he₁ n hcv)
      (ω := fun n => restrictTo (c.ι.app (n + 1)) rfl)
      (fun n => by
        rw [Category.comp_id, restrictTo_comp]
        exact restrictTo_congr (c.w _) _)
      (ext_succ hc) (fun n => (hΦ (n + 1)).trans (ha₁ n))
  exact ⟨Φ, hΦ', fun n => (hΦ (n + 1)).trans (ha₁ n)⟩

/-- The limit of the chain of cocones over the edges maps by a trivial fibration to
the slice under the spine. -/
theorem exists_trivialFibration_spine
    (hmono : ∀ n : ℕ, Mono (F.map (homOfLE n.le_succ)))
    {U : SSet.{u}} {π : ∀ n, U ⟶ leg he₁ n}
    (hU : ∀ n, π (n + 1) ≫ legStart he₀ he₁ (n + 1) = π n ≫ legEnd he₁ n)
    (glue : ∀ {Z : SSet.{u}} (y : ∀ n, Z ⟶ leg he₁ n),
      (∀ n, y (n + 1) ≫ legStart he₀ he₁ (n + 1) = y n ≫ legEnd he₁ n) →
        ∃ f : Z ⟶ U, ∀ n, f ≫ π n = y n)
    (ext : ∀ {Z : SSet.{u}} (f g : Z ⟶ U), (∀ n, f ≫ π n = g ≫ π n) → f = g)
    {ρ : spine ⟶ C} (hι : ∀ n, spineIncl n ≫ ρ = e n ≫ forget _)
    (hιc : ∀ n, restrictTo (spineIncl (n + 1)) (hι _) ≫
        restrictTo intervalZero (intervalZero_forget he₀ _) =
      restrictTo (spineIncl n) (hι n) ≫ restrictTo intervalOne (intervalOne_forget he₁ n))
    (glueP : ∀ {Z : SSet.{u}} (y : ∀ n, Z ⟶ altSlice (e n ≫ forget _)),
      (∀ n, y (n + 1) ≫ restrictTo intervalZero (intervalZero_forget he₀ _) =
        y n ≫ restrictTo intervalOne (intervalOne_forget he₁ n)) →
        ∃ f : Z ⟶ altSlice ρ, ∀ n, f ≫ restrictTo (spineIncl n) (hι n) = y n)
    (extP : ∀ {Z : SSet.{u}} (f g : Z ⟶ altSlice ρ),
      (∀ n, f ≫ restrictTo (spineIncl n) (hι n) = g ≫ restrictTo (spineIncl n) (hι n)) → f = g) :
    ∃ Ψ : U ⟶ altSlice ρ, trivialFibrations Ψ ∧
      ∀ n, Ψ ≫ restrictTo (spineIncl n) (hι n) = π n ≫ legEdge he₁ n := by
  let L : ℕ → SSet.{u} := stage c q
  let r : ∀ n, L (n + 1) ⟶ L n := back c q
  have hr : ∀ n, leftFibrations (r n) := fun n =>
    have := hmono n
    leftFibrations_restrictTo _ _
  let π' : ∀ n, L n ⟶ C := fun n => forget _
  have hrπ : ∀ n, r n ≫ π' n = π' (n + 1) := fun n => restrictTo_forget _ _
  have hπ' : ∀ n, leftFibrations (π' n) := fun n => leftFibrations_forget _
  have : ∀ n, Quasicategory (L n) := fun n => altSlice.quasicategory _
  let Y : ℕ → SSet.{u} := leg he₁
  let s : ∀ n, Y n ⟶ altSlice (const (cv n) : Δ[0] ⟶ L n) := legStart he₀ he₁
  let t : ∀ n, Y n ⟶ altSlice (const (cv (n + 1)) : Δ[0] ⟶ L (n + 1)) := legEnd he₁
  -- the chain over the spine
  let b : ℕ → ((Δ[0] : SSet.{u}) ⟶ C) := fun n => const (cv n) ≫ π' n
  have h₁ : ∀ n, intervalOne ≫ e n ≫ π' n = b (n + 1) := intervalOne_forget he₁
  have h₀ : ∀ n, intervalZero ≫ e n ≫ π' n = b n := intervalZero_forget he₀
  let ψ : ∀ n, Y n ⟶ altSlice (e n ≫ π' n) := legEdge he₁
  have hs' : ∀ n, s n ≫ postcomp (π' n) (rfl : _ = b n) =
      ψ n ≫ restrictTo intervalZero (h₀ n) := fun n => by
    simp only [s, ψ, Category.assoc]
    rw [restrictTo_postcomp (π' n) intervalZero (he₀ n) (rfl : e n ≫ π' n = _) (rfl : _ = b n)]
  have ht' : ∀ n, t n ≫ postcomp (π' (n + 1)) (rfl : _ = b (n + 1)) =
      ψ n ≫ restrictTo intervalOne (h₁ n) := fun n => by
    have hb : ((const (cv (n + 1)) : Δ[0] ⟶ L (n + 1)) ≫ r n) ≫ π' n = b (n + 1) := by
      rw [Category.assoc, hrπ]
    simp only [t, ψ, Category.assoc]
    rw [postcomp_congr (hrπ n).symm, ← postcomp_postcomp (r n) (π' n) rfl hb,
      pullback.condition_assoc,
      restrictTo_postcomp (π' n) intervalOne (he₁ n) (rfl : e n ≫ π' n = _) hb]
  obtain ⟨Ψ, hΨ⟩ := glueP (fun n => π n ≫ ψ n) fun n =>
    calc (π (n + 1) ≫ ψ (n + 1)) ≫ restrictTo intervalZero (h₀ (n + 1))
        = (π (n + 1) ≫ s (n + 1)) ≫ postcomp (π' (n + 1)) rfl :=
          (Category.assoc _ _ _).trans ((congrArg _ (hs' (n + 1)).symm).trans
            (Category.assoc _ _ _).symm)
      _ = (π n ≫ t n) ≫ postcomp (π' (n + 1)) rfl := congrArg (· ≫ _) (hU n)
      _ = (π n ≫ ψ n) ≫ restrictTo intervalOne (h₁ n) :=
          (Category.assoc _ _ _).trans ((congrArg _ (ht' n)).trans (Category.assoc _ _ _).symm)
  have hΨ' : trivialFibrations Ψ :=
    trivialFibrations_chainMap hU glue ext (φ := fun n => postcomp (π' n) (rfl : _ = b n))
      (a := fun n => restrictTo intervalZero (h₀ n))
      (b := fun n => restrictTo intervalOne (h₁ n)) (ψ := ψ) hs' ht'
      (trivialFibrations_postcomp_vertex (hπ' 0) _ rfl)
      (fun n => trivialFibrations_of_comp
        (leftFibrations_leg_postcomp (hπ' n) (hr n) (he₀ n) (he₁ n) rfl (h₀ n) (hs' n))
        (MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u}).rlp)
          (IsPullback.of_hasPullback _ _) (trivialFibrations_postcomp_vertex (hπ' n) _ rfl))
        (by
          rw [pullback.lift_snd]
          exact trivialFibrations_leg (hπ' n) (hrπ n ▸ hπ' (n + 1)) _ _ (he₁ n)))
      (ω := fun n => restrictTo (spineIncl n) (hι n)) hιc extP hΨ
  exact ⟨Ψ, hΨ', hΨ⟩

end chain

/-- In a quasicategory with colimits of small graphs, the union of an increasing sequence of
shapes has a colimit if each of the shapes has one. -/
theorem exists_isStronglyInitial_of_sequence
    (hgraph : ∀ (P : SSet.{u}) [∀ m, Small.{w} (P.obj m)] [P.HasDimensionLT 2] (p : P ⟶ C),
      ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c)
    {F : ℕ ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c) (q : c.pt ⟶ C)
    (hmono : ∀ n : ℕ, Mono (F.map (homOfLE n.le_succ)))
    (hF : ∀ n, ∃ x : (altSlice (c.ι.app n ≫ q)) _⦋0⦌, IsStronglyInitial x) :
    ∃ x : (altSlice q) _⦋0⦌, IsStronglyInitial x := by
  choose cv hcv using hF
  have : ∀ n, Quasicategory (chain.stage c q n) := fun n => altSlice.quasicategory _
  choose e he₀ he₁ using fun n =>
    exists_edge_of_isStronglyInitial (hcv n) (const (cv (n + 1)) ≫ chain.back c q n)
  obtain ⟨U, π, hU, glue, ext⟩ :=
    exists_chainLimit (chain.legStart he₀ he₁) (chain.legEnd he₁)
  obtain ⟨ρ, hι, hιc, glueP, extP⟩ := exists_spine _ _ (chain.intervalOne_forget he₁)
    (chain.intervalZero_forget he₀)
  obtain ⟨Φ, hΦ, -⟩ := chain.exists_trivialFibration_union he₀ he₁ hc hmono hcv hU glue ext
  obtain ⟨Ψ, hΨ, -⟩ :=
    chain.exists_trivialFibration_spine he₀ he₁ hmono hU glue ext hι hιc glueP extP
  exact (exists_isStronglyInitial_iff_of_trivialFibration hΦ).1
    ((exists_isStronglyInitial_iff_of_trivialFibration hΨ).2 (hgraph spine ρ))

end InfinityCat
