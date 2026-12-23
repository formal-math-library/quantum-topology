import Canon.Lemmas.InfinityCat.Filtered.ConstantEnd
import Canon.Lemmas.InfinityCat.Filtered.SectionExtension

/-!
# Points over a cocone with a given end

For a left fibration `p : Y ⟶ S`, a cocone `h : K ⊗ Δ[1] ⟶ S` and a point `y` over its apex, the
space `conePoints p h y` consists of the paths of `Y` over the legs of `h` that end at `y`; it is
a left fibration over `K`.

If the values of `p` on a filtered diagram have the value at the apex as their colimit, a finite
diagram of such paths that moves to one vertex of the filtered diagram is joined by homotopies to
a constant one.

## Main definitions

* `SSet.Eventual.conePoints`: the paths, with `conePointsBase`, `conePointsEval`, `conePointsMk`.

## Main results

* `SSet.Eventual.exists_eqvGen_homotopy_const`: finite diagrams of paths are null.
* `SSet.Eventual.exists_eqvGen_homotopy_const_of_isWeakEquivalence`: the form for one cocone.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace SSet.Eventual

variable {Y S K A A' : SSet.{u}} (p : Y ⟶ S) (h : K ⊗ Δ[1] ⟶ S) (y : Y _⦋0⦌)

/-- The paths of `Y` over the legs of a cocone that end at `y`. -/
noncomputable abbrev conePoints : SSet.{u} :=
  extensionSpace p (stdSimplex.δ (0 : Fin 2)) ((β_ Δ[1] K).hom ≫ h)
    (const y : (Δ[0] : SSet.{u}) ⊗ K ⟶ Y)

/-- The vertex of the diagram below such a path. -/
noncomputable def conePointsBase : conePoints p h y ⟶ K :=
  extensionBase _ _ _ _

/-- The end `1` of a cylinder, with its factors exchanged. -/
@[reassoc]
lemma snd_ι₁_braiding (A : SSet.{u}) :
    snd (Δ[0] : SSet.{u}) A ≫ ι₁ ≫ (β_ A Δ[1]).hom = stdSimplex.δ (0 : Fin 2) ▷ A := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, braiding_hom_fst, ι₁_snd, whiskerRight_fst,
      stdSimplex.δ_zero_eq_const, comp_const, comp_const]
  · rw [Category.assoc, Category.assoc, braiding_hom_snd, ι₁_fst, whiskerRight_snd,
      Category.comp_id]

variable {p h y}

/-- The homotopy that a family of paths is. -/
noncomputable def conePointsEval (f : A ⟶ conePoints p h y) : A ⊗ Δ[1] ⟶ Y :=
  (β_ A Δ[1]).hom ≫ extensionEval f

/-- A family of paths lies over its legs. -/
lemma conePointsEval_comp (f : A ⟶ conePoints p h y) :
    conePointsEval f ≫ p = (f ≫ conePointsBase p h y) ▷ Δ[1] ≫ h := by
  rw [conePointsEval, Category.assoc, extensionEval_comp,
    ← BraidedCategory.braiding_naturality_left_assoc, SymmetricCategory.symmetry_assoc]
  rfl

/-- A family of paths ends at `y`. -/
lemma ι₁_conePointsEval (f : A ⟶ conePoints p h y) : ι₁ ≫ conePointsEval f = const y := by
  have e := lift (stdSimplex.isTerminalObj₀.from A) (𝟙 A) ≫= extensionEval_restrict f
  rwa [← snd_ι₁_braiding, Category.assoc, lift_snd_assoc, Category.id_comp, Category.assoc,
    comp_const, comp_const] at e

/-- The family of paths given by a homotopy over the legs. -/
noncomputable def conePointsMk (H : A ⊗ Δ[1] ⟶ Y) (t : A ⟶ K) (hH : H ≫ p = t ▷ Δ[1] ≫ h)
    (h₁ : ι₁ ≫ H = const y) : A ⟶ conePoints p h y :=
  extensionMk ((β_ Δ[1] A).hom ≫ H) t
    (by rw [Category.assoc, hH, BraidedCategory.braiding_naturality_right_assoc])
    (by rw [← snd_ι₁_braiding, Category.assoc, Category.assoc, SymmetricCategory.symmetry_assoc,
      h₁, comp_const, comp_const])

/-- A family of paths built from a homotopy evaluates to it. -/
@[simp]
lemma conePointsEval_mk (H : A ⊗ Δ[1] ⟶ Y) (t : A ⟶ K) (hH : H ≫ p = t ▷ Δ[1] ≫ h)
    (h₁ : ι₁ ≫ H = const y) : conePointsEval (conePointsMk H t hH h₁) = H := by
  rw [conePointsEval, conePointsMk, extensionEval_mk, SymmetricCategory.symmetry_assoc]

/-- A family of paths built from a homotopy lies over the given vertices. -/
@[simp]
lemma conePointsMk_base (H : A ⊗ Δ[1] ⟶ Y) (t : A ⟶ K) (hH : H ≫ p = t ▷ Δ[1] ≫ h)
    (h₁ : ι₁ ≫ H = const y) : conePointsMk H t hH h₁ ≫ conePointsBase p h y = t :=
  extensionMk_base _ _ _ _

/-- Evaluation is natural. -/
@[reassoc]
lemma conePointsEval_naturality (a : A' ⟶ A) (f : A ⟶ conePoints p h y) :
    a ▷ Δ[1] ≫ conePointsEval f = conePointsEval (a ≫ f) := by
  rw [conePointsEval, conePointsEval, BraidedCategory.braiding_naturality_left_assoc,
    extensionEval_naturality]

/-- Families of paths are determined by their homotopies and their vertices. -/
lemma conePoints_hom_ext {f g : A ⟶ conePoints p h y}
    (he : conePointsEval f = conePointsEval g)
    (hb : f ≫ conePointsBase p h y = g ≫ conePointsBase p h y) : f = g :=
  extension_hom_ext ((cancel_epi (β_ A Δ[1]).hom).1 he) hb

/-- For a left fibration the paths form a left fibration over the diagram. -/
theorem leftFibrations_conePointsBase (hp : leftFibrations p)
    (hend : ι₁ ≫ h = const (p.app _ y)) : leftFibrations (conePointsBase p h y) := by
  have : Mono (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
    mono_of_mono_fac (show _ ≫ stdSimplex.isTerminalObj₀.from _ = 𝟙 _ from
      stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine leftFibrations_extensionBase hp ?_
  rw [const_comp, ← snd_ι₁_braiding, Category.assoc, Category.assoc,
    SymmetricCategory.symmetry_assoc, hend, comp_const]

section Pushed

variable {K' T Z B : SSet.{u}} {g : K ⟶ K'} {h' : K' ⊗ Δ[1] ⟶ S} {z : Z ⟶ (T ⊗ K) ⊗ Δ[1]}
  {F : Z ⟶ Y} {e : B ⊗ K ⟶ Z} {gB : B ⟶ T} {e₀ : B ⟶ Y}

/-- A family of paths over a vertex `b` of `B`, pushed to the paths ending at the image of `b`. -/
noncomputable def pushPoints (hF : IsPullback F z p ((snd T K ≫ g) ▷ Δ[1] ≫ h'))
    (sq : IsPullback e (gB ▷ K) z ι₁) (heF : e ≫ F = fst B K ≫ e₀) {b : B _⦋0⦌}
    (u : A ⟶ pathSpace z) (hu : u ≫ pathEnd z sq ≫ fst B K = const b) :
    A ⟶ conePoints p h' (e₀.app _ b) :=
  conePointsMk (pathEval u ≫ F) (u ≫ pathBase z ≫ snd T K ≫ g)
    (by rw [Category.assoc, hF.w, reassoc_of% (pathEval_comp u), ← comp_whiskerRight_assoc,
      Category.assoc])
    (by rw [← Category.assoc, ← pathEnd_comp sq, Category.assoc, Category.assoc, heF,
      ← Category.assoc (pathEnd z sq), ← Category.assoc u, hu, const_comp])

variable (hF : IsPullback F z p ((snd T K ≫ g) ▷ Δ[1] ≫ h'))
  (sq : IsPullback e (gB ▷ K) z ι₁) (heF : e ≫ F = fst B K ≫ e₀) {b : B _⦋0⦌}

/-- Pushing is natural. -/
lemma comp_pushPoints (a : A' ⟶ A) (u : A ⟶ pathSpace z)
    (hu : u ≫ pathEnd z sq ≫ fst B K = const b) :
    a ≫ pushPoints hF sq heF u hu =
      pushPoints hF sq heF (a ≫ u) (by rw [Category.assoc, hu, comp_const]) := by
  refine conePoints_hom_ext ?_ ?_
  · rw [← conePointsEval_naturality, pushPoints, pushPoints, conePointsEval_mk, conePointsEval_mk,
      pathEval_naturality_assoc]
  · rw [Category.assoc, pushPoints, pushPoints, conePointsMk_base, conePointsMk_base,
      Category.assoc]

/-- A problem lies over its vertex of `B`. -/
lemma pathEnd_fst_eq_const {k : K _⦋0⦌} {u : A ⟶ pathSpace z}
    (hu : u ≫ pathEnd z sq = lift (const b) (const k)) :
    u ≫ pathEnd z sq ≫ fst B K = const b := by
  rw [reassoc_of% hu, lift_fst]

/-- A homotopy of families of paths over `b` gives one of the pushed families. -/
lemma homotopy_pushPoints {u u' : A ⟶ pathSpace z} (G : A ⊗ Δ[1] ⟶ pathSpace z)
    (hG : G ≫ pathEnd z sq ≫ fst B K = const b) (h₀ : ι₀ ≫ G = u) (h₁ : ι₁ ≫ G = u')
    (hu : u ≫ pathEnd z sq ≫ fst B K = const b)
    (hu' : u' ≫ pathEnd z sq ≫ fst B K = const b) :
    Nonempty (Homotopy (pushPoints hF sq heF u hu) (pushPoints hF sq heF u' hu')) := by
  refine ⟨RelativeMorphism.Homotopy.mk (pushPoints hF sq heF G hG) ?_ ?_ (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim)⟩
  · subst h₀; exact comp_pushPoints hF sq heF _ _ hG
  · subst h₁; exact comp_pushPoints hF sq heF _ _ hG

/-- If the problem of a path between two families is solvable, their pushed families are joined
by homotopies. -/
lemma eqvGen_pushPoints_of_solvable {k : K _⦋0⦌} {u : A ⊗ (∂Δ[1] : SSet.{u}) ⟶ pathSpace z}
    (hsolv : Solvable (pathEnd z sq) (A ◁ ∂Δ[1].ι) (const b) k u) :
    ∀ (u₀ u₁ : A ⟶ pathSpace z), endIncl A 0 ≫ u = u₀ → endIncl A 1 ≫ u = u₁ →
      ∀ (hu₀ : u₀ ≫ pathEnd z sq ≫ fst B K = const b)
        (hu₁ : u₁ ≫ pathEnd z sq ≫ fst B K = const b),
      Relation.EqvGen (fun a c : A ⟶ conePoints p h' (e₀.app _ b) => Nonempty (Homotopy a c))
        (pushPoints hF sq heF u₀ hu₀) (pushPoints hF sq heF u₁ hu₁) := by
  induction hsolv with
  | base w hw =>
    intro u₀ u₁ h₀ h₁ hu₀ hu₁
    refine .rel _ _ (homotopy_pushPoints hF sq heF w ?_ ?_ ?_ hu₀ hu₁)
    · rw [reassoc_of% hw, lift_fst]
    · rw [← h₀, ← (endIncl_whiskerLeft A).1, Category.assoc]
    · rw [← h₁, ← (endIncl_whiskerLeft A).2, Category.assoc]
  | @step k k' u ed H hH hH₀ _ ih =>
    intro u₀ u₁ h₀ h₁ hu₀ hu₁
    have hHb : ∀ ε : Fin 2,
        (endIncl A ε ▷ Δ[1] ≫ H) ≫ pathEnd z sq ≫ fst B K = const b := fun ε => by
      rw [Category.assoc, reassoc_of% hH, lift_fst, comp_const, comp_const, comp_const]
    have hv : ∀ ε : Fin 2,
        (endIncl A ε ≫ ι₁ ≫ H) ≫ pathEnd z sq ≫ fst B K = const b := fun ε => by
      rw [← ι₁_comp_assoc, Category.assoc, hHb, comp_const]
    refine .trans _ _ _ (.rel _ _ (homotopy_pushPoints hF sq heF _ (hHb 0) ?_ ?_ hu₀ (hv 0)))
      (.trans _ _ _ (ih _ _ rfl rfl (hv 0) (hv 1))
        (.symm _ _ (.rel _ _ (homotopy_pushPoints hF sq heF _ (hHb 1) ?_ ?_ hu₁ (hv 1)))))
    · rw [ι₀_comp_assoc, hH₀, h₀]
    · rw [ι₁_comp_assoc]
    · rw [ι₀_comp_assoc, hH₀, h₁]
    · rw [ι₁_comp_assoc]

/-- Families over `b` and one vertex of `K` move to a vertex over which there is a point. -/
lemma exists_point_of_solvable (hz : leftFibrations z) {M : SSet.{u}} {i : M ⟶ (Δ[0] : SSet.{u})}
    {k : K _⦋0⦌} {u₀ : M ⟶ pathSpace z}
    (hsolv : Solvable (pathEnd z sq) i (const b) k u₀) :
    ∀ (u : A ⟶ pathSpace z) (hu : u ≫ pathEnd z sq = lift (const b) (const k)),
      ∃ (k' : K _⦋0⦌) (w : Δ[0] ⟶ pathSpace z) (u' : A ⟶ pathSpace z)
        (_ : w ≫ pathEnd z sq = lift (const b) (const k'))
        (hu' : u' ≫ pathEnd z sq = lift (const b) (const k')),
        Relation.EqvGen (fun a c : A ⟶ conePoints p h' (e₀.app _ b) => Nonempty (Homotopy a c))
          (pushPoints hF sq heF u (pathEnd_fst_eq_const sq hu))
          (pushPoints hF sq heF u' (pathEnd_fst_eq_const sq hu')) := by
  induction hsolv with
  | base w hw => exact fun u hu => ⟨_, w, u, hw, hu, .refl _⟩
  | @step k k' x ed H _ _ _ ih =>
    intro u hu
    obtain ⟨G, hG, hG₀⟩ := exists_transport (leftFibrations_pathEnd sq hz) u hu ed
    have hGb : G ≫ pathEnd z sq ≫ fst B K = const b := by
      rw [reassoc_of% hG, lift_fst, comp_const]
    have hu₁ : (ι₁ ≫ G) ≫ pathEnd z sq = lift (const b) (const k') := by
      rw [Category.assoc, hG, comp_lift, ι₁_fst_assoc, Edge.ι₁_snd_toMap]
    obtain ⟨k'', w, u', hw, hu', hrel⟩ := ih (ι₁ ≫ G) hu₁
    exact ⟨k'', w, u', hw, hu', .trans _ _ _
      (.rel _ _ (homotopy_pushPoints hF sq heF G hGb hG₀ rfl (pathEnd_fst_eq_const sq hu)
        (pathEnd_fst_eq_const sq hu₁))) hrel⟩

end Pushed

/-- **Finite diagrams of paths are null.**  Let `z` be the values of `p` over the composite of a
cocone `h'` with `g : K ⟶ K'`, with `B` a Kan complex at the apex that is weakly equivalent to
the paths. If `K` is filtered, a finite diagram in the paths ending at a point of `B` whose
vertices move to one vertex of `K` is joined by homotopies to a constant one. -/
theorem exists_eqvGen_homotopy_const {K' T Z B : SSet.{u}} [KanComplex B] {g : K ⟶ K'}
    {h' : K' ⊗ Δ[1] ⟶ S} {z : Z ⟶ (T ⊗ K) ⊗ Δ[1]} {F : Z ⟶ Y} {e : B ⊗ K ⟶ Z} {gB : B ⟶ T}
    {e₀ : B ⟶ Y} (hp : leftFibrations p)
    (hF : IsPullback F z p ((snd T K ≫ g) ▷ Δ[1] ≫ h')) (sq : IsPullback e (gB ▷ K) z ι₁)
    (heF : e ≫ F = fst B K ≫ e₀)
    (hK : ∀ (A : SSet.{u}) [A.Finite] (s : A ⟶ K), ∃ (v : K _⦋0⦌) (H : A ⊗ Δ[1] ⟶ K),
      ι₀ ≫ H = s ∧ ι₁ ≫ H = const v)
    (hw : HigherCat.IsWeakEquivalence (pathEnd z sq ≫ fst B K)) (b : B _⦋0⦌)
    (hend : ι₁ ≫ h' = const (p.app _ (e₀.app _ b)))
    [A.Finite] (s : A ⟶ conePoints p h' (e₀.app _ b)) {k : K _⦋0⦌} (H₀ : A ⊗ Δ[1] ⟶ K')
    (hH₀ : ι₀ ≫ H₀ = s ≫ conePointsBase p h' (e₀.app _ b))
    (hH₁ : ι₁ ≫ H₀ = const (g.app _ k)) :
    ∃ (k' : K _⦋0⦌) (m : (conePoints p h' (e₀.app _ b)) _⦋0⦌),
      (conePointsBase p h' _).app _ m = g.app _ k' ∧
        Relation.EqvGen (fun a c : A ⟶ conePoints p h' (e₀.app _ b) => Nonempty (Homotopy a c))
          s (const m) := by
  have hz : leftFibrations z :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hF hp
  have hq := leftFibrations_pathEnd sq hz
  -- move the diagram over one vertex
  have hM := leftFibrations_conePointsBase (h := h') (y := e₀.app _ b) hp (hend := hend)
  obtain ⟨G, hG, -, hG₀⟩ := hM.exists_homotopy_lift (⊥ : A.Subcomplex).ι H₀
    ((⊥ : A.Subcomplex).ι ▷ _ ≫ fst _ _ ≫ s) s (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim)
    hH₀.symm (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2.elim)
  let t : A ⟶ T ⊗ K := lift (const (gB.app _ b)) (const k)
  let u : A ⟶ pathSpace z := pathMk (hF.lift (conePointsEval (ι₁ ≫ G)) (t ▷ Δ[1]) (by
    rw [conePointsEval_comp, Category.assoc, hG, hH₁, ← comp_whiskerRight_assoc]
    simp [t])) t (hF.lift_snd _ _ _)
  have hu : u ≫ pathEnd z sq = lift (const b) (const k) := by
    apply sq.hom_ext
    · rw [Category.assoc, pathEnd_comp, pathEval_pathMk]
      apply hF.hom_ext
      · rw [Category.assoc, hF.lift_fst, ι₁_conePointsEval, Category.assoc, heF, lift_fst_assoc,
          const_comp]
      · rw [Category.assoc, hF.lift_snd, ι₁_comp, Category.assoc, sq.w, lift_whiskerRight_assoc,
          const_comp]
    · rw [Category.assoc, pathEnd_base, pathMk_base, lift_whiskerRight, const_comp]
  have hpush : pushPoints hF sq heF u (pathEnd_fst_eq_const sq hu) = ι₁ ≫ G := by
    refine conePoints_hom_ext ?_ ?_
    · rw [pushPoints, conePointsEval_mk, pathEval_pathMk, hF.lift_fst]
    · rw [pushPoints, conePointsMk_base, Category.assoc, hG, hH₁]
      simp [u, t, reassoc_of% (pathMk_base (z := z))]
  have hs : Nonempty (Homotopy s (ι₁ ≫ G)) := ⟨RelativeMorphism.Homotopy.mk G hG₀ rfl
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim)⟩
  -- a point over a later vertex
  have hsolv₀ := solvable_of_isWeakEquivalence hq hK hw (i := (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι)
    (v := const b) (k := k) (u := Subcomplex.isInitialBot.to _)
    (Subcomplex.isInitialBot.hom_ext _ _)
  obtain ⟨k', w, u', hw', hu', hrel⟩ := exists_point_of_solvable hF sq heF hz hsolv₀ u hu
  -- a path to it
  let w' : A ⟶ pathSpace z := stdSimplex.isTerminalObj₀.from A ≫ w
  have hw'' : w' ≫ pathEnd z sq = lift (const b) (const k') := by
    rw [Category.assoc, hw', comp_lift, comp_const, comp_const]
  let x : A ⊗ (∂Δ[1] : SSet.{u}) ⟶ pathSpace z :=
    (ρ_ _).inv ≫ endsDesc ((ρ_ _).hom ≫ u') ((ρ_ _).hom ≫ w')
  have hx₀ : endIncl A 0 ≫ x = u' := by
    rw [rightUnitor_inv_naturality_assoc, endIncl_zero_endsDesc, Iso.inv_hom_id_assoc]
  have hx₁ : endIncl A 1 ≫ x = w' := by
    rw [rightUnitor_inv_naturality_assoc, endIncl_one_endsDesc, Iso.inv_hom_id_assoc]
  have : Mono (A ◁ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι) := by
    have : ∀ n, Mono ((A ◁ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app n) := fun n ↦ by
      rw [mono_iff_injective]
      rintro ⟨a, c⟩ ⟨a', c'⟩ h
      exact Prod.ext (congrArg Prod.fst h :) (Subtype.ext (congrArg Prod.snd h :))
    exact NatTrans.mono_of_mono_app _
  have hxq : x ≫ pathEnd z sq = lift (A ◁ ∂Δ[1].ι ≫ const b) (const k') := by
    refine ends_hom_ext' fun ε => ?_
    fin_cases ε <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [reassoc_of% hx₀, hu', comp_lift, comp_const, comp_const, comp_const]
    · rw [reassoc_of% hx₁, hw'', comp_lift, comp_const, comp_const, comp_const]
  have hsolv₁ := solvable_of_isWeakEquivalence hq hK hw (i := A ◁ ∂Δ[1].ι) (v := const b)
    (k := k') (u := x) hxq
  have hwb : w ≫ pathEnd z sq ≫ fst B K = const b := pathEnd_fst_eq_const sq hw'
  let m := yonedaEquiv (pushPoints hF sq heF w hwb)
  refine ⟨k', m, ?_, .trans _ _ _ (.rel _ _ hs) (.trans _ _ _ (hpush ▸ hrel) ?_)⟩
  · rw [← yonedaEquiv_comp, pushPoints, conePointsMk_base, ← pathEnd_base sq,
      Category.assoc, reassoc_of% hw']
    simp [yonedaEquiv_const]
  · have hm : pushPoints hF sq heF w' (pathEnd_fst_eq_const sq hw'') = const m := by
      rw [← comp_pushPoints hF sq heF _ w hwb, show pushPoints hF sq heF w hwb = const m from yonedaEquiv.injective (yonedaEquiv_const m).symm,
        comp_const]
    rw [← hm]
    exact eqvGen_pushPoints_of_solvable hF sq heF hsolv₁ u' w' hx₀ hx₁ _ _

/-- **Finite diagrams of paths are null, for one cocone.**  It is enough that the values of `p`
over the diagram be weakly equivalent to those over the whole cocone. -/
theorem exists_eqvGen_homotopy_const_of_isWeakEquivalence {K' : SSet.{u}} {g : K ⟶ K'}
    {h' : K' ⊗ Δ[1] ⟶ S} (hp : leftFibrations p)
    (hK : ∀ (A : SSet.{u}) [A.Finite] (s : A ⟶ K), ∃ (v : K _⦋0⦌) (H : A ⊗ Δ[1] ⟶ K),
      ι₀ ≫ H = s ∧ ι₁ ≫ H = const v)
    (hw : HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd p ((snd (Δ[0] : SSet.{u}) K ≫ g) ▷ Δ[1] ≫ h')) ι₀))
    {y : Y _⦋0⦌} (hend : ι₁ ≫ h' = const (p.app _ y))
    [A.Finite] (s : A ⟶ conePoints p h' y) {k : K _⦋0⦌} (H₀ : A ⊗ Δ[1] ⟶ K')
    (hH₀ : ι₀ ≫ H₀ = s ≫ conePointsBase p h' y) (hH₁ : ι₁ ≫ H₀ = const (g.app _ k)) :
    ∃ (k' : K _⦋0⦌) (m : (conePoints p h' y) _⦋0⦌),
      (conePointsBase p h' _).app _ m = g.app _ k' ∧
        Relation.EqvGen (fun a c : A ⟶ conePoints p h' y => Nonempty (Homotopy a c))
          s (const m) := by
  obtain ⟨x, hx⟩ : ∃ x, p.app _ y = x := ⟨_, rfl⟩
  let c : (Δ[0] : SSet.{u}) ⟶ S := const x
  let h₀ := (snd (Δ[0] : SSet.{u}) K ≫ g) ▷ Δ[1] ≫ h'
  let gB := pullback.snd p c
  have : KanComplex (Δ[0] : SSet.{u}) :=
    (isFibrant_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2 inferInstance
  have := leftFibrations.fibration_of_kanComplex (q := gB)
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback p c) hp)
  have : KanComplex (pullback p c) :=
    (isFibrant_iff_of_isTerminal gB stdSimplex.isTerminalObj₀).2 inferInstance
  have hc : (ι₁ : (Δ[0] : SSet.{u}) ⊗ K ⟶ _) ≫ h₀ = fst _ _ ≫ c := by
    rw [ι₁_comp_assoc, hend, hx, comp_const, comp_const]
  have heF : constEnd p hc ≫ pullback.fst p h₀ = fst _ _ ≫ pullback.fst p c := constEnd_fst p hc
  have sq := isPullback_constEnd p hc
  have hKc : HigherCat.IsWeakEquivalence (toUnit K) := by
    have h := CobordismProgram.isWeakEquivalence_of_sSet (isContractible_of_finite_nullhomotopic hK)
    rw [toUnit_unique (toUnit K) (stdSimplex.isTerminalObj₀.from K ≫ toUnit _)]
    exact h.comp isWeakEquivalence_toUnit_point
  have hz : leftFibrations (pullback.snd p h₀) := MorphismProperty.of_isPullback
    (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback p h₀) hp
  let b : (pullback p c) _⦋0⦌ := yonedaEquiv (pullback.lift (const y) (𝟙 _)
    (by rw [const_comp, hx, Category.id_comp]))
  have hb : (pullback.fst p c).app _ b = y := by
    rw [← yonedaEquiv_comp, pullback.lift_fst, yonedaEquiv_const]
  clear_value b
  subst hb
  exact exists_eqvGen_homotopy_const hp (IsPullback.of_hasPullback p h₀) sq heF hK
    (isWeakEquivalence_pathEnd_fst hz sq hKc k hw) b hend s H₀ hH₀ hH₁

end SSet.Eventual
