import Canon.Lemmas.InfinityCat.LocalObjects.Cone
import Canon.Lemmas.InfinityCat.Filtered.Cells
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# Transformations with orthogonal components

A transformation `H : K ⊗ Δ[1] ⟶ C` all of whose components are orthogonal edges has an
orthogonal end `0`: lifts of its source extend, uniquely up to coherent homotopy, to lifts of the
whole.  On a simplex the horn of last index deforms to the last vertex; the missing face is a
simplex of smaller dimension.

This replaces the argument that a left fibration with contractible fibres is a trivial fibration
(Lurie, *Higher topos theory*, Lemma 2.1.3.4).

## Main definitions and results

* `InfinityCat.LiftsHomotopiesFromOne.isOrth_of_deformation`: deformations into a subset.
* `InfinityCat.deformToLast`: the deformation of a simplex to its last vertex.
* `InfinityCat.LiftsHomotopiesFromOne.isOrth_ι₀`: the theorem.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits

namespace InfinityCat

variable {R C : SSet.{u}} {π : R ⟶ C}

/-- A simplicial subset into which the whole deforms, itself preserved, is orthogonal to a map
that lifts homotopies from the end `1`. -/
theorem LiftsHomotopiesFromOne.isOrth_of_deformation (hπ : LiftsHomotopiesFromOne π)
    {B : SSet.{u}} (S : B.Subcomplex) (p : B ⟶ C) (φ : B ⊗ Δ[1] ⟶ B) (hφ₀ : ι₀ ≫ φ = 𝟙 B)
    (hφS : ∀ d (x : B.obj d) (t : (Δ[1] : SSet.{u}).obj d), x ∈ S.obj d → φ.app d (x, t) ∈ S.obj d)
    (hφ₁ : ∀ d (x : B.obj d), φ.app d (x, endSimplex d 1) ∈ S.obj d) :
    IsOrth π p S.ι := by
  let Λ : (Δ[1] : SSet.{u}).Subcomplex := Λ[1, 1]
  let A := S.unionProd Λ
  have hA : ∀ d (y : (A : SSet.{u}).obj d), φ.app d y.1 ∈ S.obj d := fun d y => by
    obtain ⟨⟨x, t⟩, hy⟩ := y
    obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 hy
    · have ht : t = endSimplex d 1 :=
        congrArg (fun ψ : (Λ[1, 1] : SSet.{u}) ⟶ Δ[1] => ψ.app d ⟨t, h⟩) horn_one_one_ι
      exact ht ▸ hφ₁ d x
    · exact hφS d x t h
  let rA : (A : SSet.{u}) ⟶ (S : SSet.{u}) := Subcomplex.lift (A.ι ≫ φ) (by
    rintro d _ ⟨y, rfl⟩
    exact hA d y)
  let sA : (S : SSet.{u}) ⟶ (A : SSet.{u}) := Subcomplex.lift (S.ι ≫ ι₀) (by
    rintro d _ ⟨y, rfl⟩
    exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr y.2))
  refine IsOrth.of_retract (i' := A.ι) (sA := sA) (rA := rA) (sW := ι₀) (rW := φ) ?_ hφ₀ rfl rfl
    (hπ.isOrth_unionProd S _)
  rw [← cancel_mono S.ι, Category.id_comp]
  exact (congrArg (S.ι ≫ ·) hφ₀).trans (Category.comp_id _)

/-- The deformation of a simplex onto its last vertex. -/
def deformToLast (n : ℕ) : (Δ[n] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n] :=
  mapOfPair ⟨fun x => if x.2 = 0 then x.1 else Fin.last n, fun x y h => by
    dsimp only
    split_ifs with hx hy hy
    · exact h.1
    · exact Fin.le_last _
    · exact absurd (le_antisymm (h.2.trans hy.le) (Fin.zero_le _)) hx
    · exact le_rfl⟩

/-- At the end `0` the deformation is the identity. -/
theorem ι₀_deformToLast (n : ℕ) : ι₀ ≫ deformToLast.{u} n = 𝟙 _ := by
  ext d y
  exact stdSimplex.ext _ _ fun _ => rfl

/-- At the end `1` the deformation is constant at the last vertex. -/
theorem deformToLast_app_one (n : ℕ) (d : SimplexCategoryᵒᵖ) (y : (Δ[n] : SSet.{u}).obj d) :
    (deformToLast n).app d (y, endSimplex d 1) =
      (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : (Δ[n] : SSet.{u}) ⟶ Δ[n]).app d y :=
  stdSimplex.ext _ _ fun _ => rfl

/-- The last vertex is in the horn of last index. -/
theorem const_last_mem_horn (n : ℕ) (d : SimplexCategoryᵒᵖ) (y : (Δ[n + 1] : SSet.{u}).obj d) :
    (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) : Δ[n + 1] ⟶ Δ[n + 1]).app d y ∈
      (Λ[n + 1, Fin.last (n + 1)] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj d := by
  rw [mem_horn_iff, ne_eq, Set.eq_univ_iff_forall]
  intro h
  obtain ⟨i, hi⟩ | h := h 0
  · exact absurd hi (Fin.last_pos.ne')
  · exact absurd h (Fin.last_pos.ne)

/-- The deformation preserves the horn of last index. -/
theorem deformToLast_mem_horn (n : ℕ) (d : SimplexCategoryᵒᵖ) (y : (Δ[n + 1] : SSet.{u}).obj d)
    (t : (Δ[1] : SSet.{u}).obj d)
    (hy : y ∈ (Λ[n + 1, Fin.last (n + 1)] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj d) :
    (deformToLast (n + 1)).app d (y, t) ∈
      (Λ[n + 1, Fin.last (n + 1)] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj d := by
  rw [mem_horn_iff, ne_eq, Set.eq_univ_iff_forall] at hy ⊢
  push Not at hy ⊢
  obtain ⟨i, hi⟩ := hy
  refine ⟨i, fun h => ?_⟩
  obtain ⟨l, hl⟩ | h := h
  · change (if stdSimplex.asOrderHom t l = 0 then stdSimplex.asOrderHom y l else Fin.last _) = i at hl
    split_ifs at hl with ht
    · exact hi (Or.inl ⟨l, hl⟩)
    · exact hi (Or.inr hl.symm)
  · exact hi (Or.inr h)

/-- The rim of the prism on a simplex: the prism on its boundary and its end `0`. -/
noncomputable abbrev prismRim (n : ℕ) : (Δ[n] ⊗ Δ[1] : SSet.{u}).Subcomplex :=
  (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).unionProd Λ[1, 0]

/-- The rim of the prism relative to the horn of last index. -/
noncomputable abbrev hornRim (n : ℕ) : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}).Subcomplex :=
  (Λ[n + 1, Fin.last (n + 1)] : (Δ[n + 1] : SSet.{u}).Subcomplex).unionProd Λ[1, 0]

/-- The prism deforms into the rim of the horn of last index. -/
theorem LiftsHomotopiesFromOne.isOrth_hornRim (hπ : LiftsHomotopiesFromOne π) (n : ℕ)
    (p : Δ[n + 1] ⊗ Δ[1] ⟶ C) : IsOrth π p (hornRim n).ι := by
  refine hπ.isOrth_of_deformation _ p (CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ deformToLast (n + 1))
    (fst _ _ ≫ snd _ _)) ?_ ?_ ?_
  · ext d ⟨y, e⟩
    · exact congrArg (fun φ : (Δ[n + 1] : SSet.{u}) ⟶ _ => φ.app d y) (ι₀_deformToLast _)
    · rfl
  · rintro d ⟨y, e⟩ t hy
    obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 hy
    · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h)
    · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (deformToLast_mem_horn n d y t h))
  · rintro d ⟨y, e⟩
    refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ?_)
    change (deformToLast (n + 1)).app d (y, endSimplex d 1) ∈ _
    rw [deformToLast_app_one]
    exact const_last_mem_horn n d y

/-- The face opposite to the last vertex of a simplex, times an interval. -/
noncomputable abbrev lastFacePrism (n : ℕ) : Δ[n] ⊗ Δ[1] ⟶ (Δ[n + 1] ⊗ Δ[1] : SSet.{u}) :=
  stdSimplex.δ (Fin.last (n + 1)) ▷ Δ[1]

/-- The face opposite to the last vertex meets the rim of the horn in the rim of the face. -/
theorem preimage_hornRim (n : ℕ) :
    (hornRim n).preimage (lastFacePrism.{u} n) = prismRim n := by
  ext d ⟨y, e⟩
  refine (Subcomplex.mem_unionProd_iff _ _ _).trans
    (Iff.trans ?_ (Subcomplex.mem_unionProd_iff _ _ _).symm)
  refine or_congr Iff.rfl ?_
  change (stdSimplex.δ (Fin.last (n + 1))).app d y ∈ _ ↔ _
  rw [mem_horn_iff, ne_eq, Set.eq_univ_iff_forall]
  refine not_congr ⟨fun h j => ?_, fun h j => ?_⟩
  · obtain ⟨l, hl⟩ | hl := h j.castSucc
    · refine ⟨l, Fin.castSucc_injective _ ?_⟩
      refine Eq.trans ?_ hl
      exact (Fin.succAbove_last_apply _).symm
    · exact absurd hl (Fin.castSucc_lt_last j).ne
  · obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last j
    · obtain ⟨l, hl⟩ := h j
      exact Or.inl ⟨l, (Fin.succAbove_last_apply _).trans (congrArg Fin.castSucc hl)⟩
    · exact Or.inr rfl

/-- The rim of a prism is the rim of the horn with the face opposite to the last vertex. -/
theorem hornRim_sup_range (n : ℕ) :
    hornRim n ⊔ Subcomplex.range (lastFacePrism.{u} n) = prismRim (n + 1) := by
  ext d ⟨y, e⟩
  constructor
  · rintro (h | ⟨⟨z, e'⟩, hz⟩)
    · obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 h
      · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h)
      · refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ?_)
        rw [mem_horn_iff, ne_eq, Set.eq_univ_iff_forall] at h
        exact fun hs => h fun j => Or.inl (hs j)
    · refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr fun hs => ?_)
      obtain ⟨l, hl⟩ := hs (Fin.last (n + 1))
      have hl' : (stdSimplex.δ (Fin.last (n + 1))).app d z = y := congrArg Prod.fst hz
      rw [← hl'] at hl
      exact absurd ((Fin.succAbove_last_apply _).symm.trans hl) (Fin.castSucc_lt_last _).ne
  · intro h
    obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 h
    · exact Or.inl ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))
    · by_cases hh : y ∈ (Λ[n + 1, Fin.last (n + 1)] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj d
      · exact Or.inl ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hh))
      · right
        rw [mem_horn_iff, ne_eq, not_not, Set.eq_univ_iff_forall] at hh
        have hne : ∀ l, stdSimplex.asOrderHom y l ≠ Fin.last (n + 1) := fun l hl => h fun j => by
          obtain hj | hj := hh j
          · exact hj
          · exact ⟨l, hl.trans hj.symm⟩
        let z : (Δ[n] : SSet.{u}).obj d := stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
          ⟨fun l => (stdSimplex.asOrderHom y l).castPred (hne l), fun a b hab =>
            Fin.le_def.2 (Fin.le_def.1 ((stdSimplex.asOrderHom y).monotone hab))⟩)
        refine ⟨(z, e), Prod.ext (stdSimplex.ext _ _ fun l => ?_) rfl⟩
        exact (Fin.succAbove_last_apply _).trans (Fin.castSucc_castPred _ (hne l))

/-- A transformation with orthogonal components has an orthogonal end `0` on each simplex,
relative to the boundary. -/
theorem LiftsHomotopiesFromOne.isOrth_prismRim (hπ : LiftsHomotopiesFromOne π) :
    ∀ (n : ℕ) (p : Δ[n] ⊗ Δ[1] ⟶ C),
      (∀ k : (Δ[n] : SSet.{u}) _⦋0⦌, IsOrth π (lift (SSet.const k) (𝟙 Δ[1]) ≫ p)
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1])) →
      IsOrth π p (prismRim n).ι := by
  intro n
  induction n with
  | zero =>
    intro p hp
    have hmem : ∀ d (y : (prismRim.{u} 0 : SSet.{u}).obj d),
        y.1.2 = (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]).app d y.1.1 :=
      fun d y => by
      obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 y.2
      · exact congrArg (fun φ : (Λ[1, 0] : SSet.{u}) ⟶ Δ[1] => φ.app d ⟨y.1.2, h⟩) horn_one_zero_ι
      · exact absurd (fun j => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩) h
    let e : (prismRim.{u} 0 : SSet.{u}) ≅ Δ[0] :=
      { hom := (prismRim 0).ι ≫ fst _ _
        inv := lift (𝟙 _) (SSet.const hornZeroVertex) ≫ Subcomplex.unionProd.ι₁ _ _
        hom_inv_id := by
          ext d y
          exact Subtype.ext (Prod.ext rfl (hmem d y).symm)
        inv_hom_id := rfl }
    refine IsOrth.of_retract (i' := (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]))
      (sA := e.hom) (rA := e.inv) (sW := snd _ _)
      (rW := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)) e.hom_inv_id
      (CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) rfl) ?_ ?_ ?_
    · ext d y
      exact hmem d y
    · exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) rfl
    · have e' : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[1] ⟶ (Δ[0] : SSet.{u})) =
          stdSimplex.isTerminalObj₀.from _ := stdSimplex.isTerminalObj₀.hom_ext _ _
      exact e' ▸ hp (stdSimplex.obj₀Equiv.symm 0)
  | succ n ih =>
    intro p hp
    have hle : hornRim.{u} n ≤ prismRim (n + 1) := hornRim_sup_range n ▸ le_sup_left
    have hface : IsOrth π (lastFacePrism n ≫ p) (prismRim n).ι := ih _ fun k => by
      have h := hp ((stdSimplex.δ (Fin.last (n + 1))).app _ k)
      rwa [← const_comp, ← Category.id_comp (𝟙 (Δ[1] : SSet.{u})), ← lift_map, Category.assoc,
        tensorHom_id] at h
    have h₁ : IsOrth π ((prismRim (n + 1)).ι ≫ p) (Subcomplex.homOfLE hle) := by
      have key : ∀ T (hT : hornRim.{u} n ⊔ Subcomplex.range (lastFacePrism n) = T)
          (hle' : hornRim n ≤ T) P (hP : (hornRim n).preimage (lastFacePrism.{u} n) = P)
          (hP' : IsOrth π (lastFacePrism n ≫ p) P.ι),
          IsOrth π (T.ι ≫ p) (Subcomplex.homOfLE hle') := by
        rintro T rfl _ P rfl hP'
        refine IsOrth.of_isPushout (Subcomplex.isPushout_preimage_sup_range (hornRim n)
          (lastFacePrism.{u} n) fun m z z' _ h => ?_) hP'
        have hinj : Function.Injective ((stdSimplex.δ.{u} (Fin.last (n + 1))).app m) :=
          (mono_iff_injective _).1 inferInstance
        exact Prod.ext (hinj (congrArg Prod.fst h :)) (congrArg Prod.snd h :)
      exact key _ (hornRim_sup_range n) hle _ (preimage_hornRim n) hface
    exact IsOrth.of_comp_left hπ h₁ (by
      rw [Subcomplex.homOfLE_ι]
      exact hπ.isOrth_hornRim n p)

variable {K : SSet.{u}}

/-- **Transformations with orthogonal components.**  If every component of `H : K ⊗ Δ[1] ⟶ C` is
an orthogonal edge then the end `0` of the cylinder is orthogonal over `H`. -/
theorem LiftsHomotopiesFromOne.isOrth_ι₀ (hπ : LiftsHomotopiesFromOne π) (H : K ⊗ Δ[1] ⟶ C)
    (hH : ∀ k : K _⦋0⦌, IsOrth π (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1])) :
    IsOrth π H (ι₀ : K ⟶ K ⊗ Δ[1]) := by
  intro N M g₁ g₂ h₁ h₂ h
  -- families of lifts over the simplices of `K`
  let T : SSet.{u} := N ⊗ Δ[1]
  let M' : SSet.{u} := (M : SSet.{u}) ⊗ Δ[1]
  let r₀ : (ihom T).obj R ⟶ (ihom N).obj R := (MonoidalClosed.pre (ι₀ : N ⟶ T)).app R
  let rM : (ihom T).obj R ⟶ (ihom M').obj R := (MonoidalClosed.pre (M.ι ▷ Δ[1])).app R
  let rπ : (ihom T).obj R ⟶ (ihom T).obj C := (ihom T).map π
  let s₀ : K ⟶ (ihom N).obj R := MonoidalClosed.curry g₁
  let sM : K ⟶ (ihom M').obj R := MonoidalClosed.curry (CartesianMonoidalCategory.lift
    (fst M' K ≫ fst _ _) (CartesianMonoidalCategory.lift (snd M' K) (fst M' K ≫ snd _ _)) ≫ g₂)
  let sπ : K ⟶ (ihom T).obj C := MonoidalClosed.curry
    (CartesianMonoidalCategory.lift (snd T K) (fst T K ≫ snd _ _) ≫ H)
  let E := pullback (CartesianMonoidalCategory.lift r₀ (CartesianMonoidalCategory.lift rM rπ))
    (CartesianMonoidalCategory.lift s₀ (CartesianMonoidalCategory.lift sM sπ))
  let q : E ⟶ K := pullback.snd _ _
  -- a family over `v` is a lift with the three prescribed parts
  have hmk : ∀ {Z : SSet.{u}} (v : Z ⟶ K) (G : T ⊗ Z ⟶ R),
      (ι₀ : N ⟶ T) ▷ Z ≫ G = N ◁ v ≫ g₁ →
      M.ι ▷ Δ[1] ▷ Z ≫ G = M' ◁ v ≫ CartesianMonoidalCategory.lift
        (fst M' K ≫ fst _ _) (CartesianMonoidalCategory.lift (snd M' K) (fst M' K ≫ snd _ _)) ≫
          g₂ →
      G ≫ π = T ◁ v ≫ CartesianMonoidalCategory.lift (snd T K) (fst T K ≫ snd _ _) ≫ H →
      ∃ f : Z ⟶ E, f ≫ q = v ∧ MonoidalClosed.uncurry (f ≫ pullback.fst _ _) = G := by
    intro Z v G e₀ eM eπ
    refine ⟨pullback.lift (MonoidalClosed.curry G) v ?_, pullback.lift_snd _ _ _,
      by rw [pullback.lift_fst, MonoidalClosed.uncurry_curry]⟩
    simp only [comp_lift, r₀, rM, rπ, s₀, sM, sπ, MonoidalClosed.curry_pre_app,
      ← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_right, e₀, eM, eπ]
  have hget : ∀ {Z : SSet.{u}} (f : Z ⟶ E),
      (ι₀ : N ⟶ T) ▷ Z ≫ MonoidalClosed.uncurry (f ≫ pullback.fst _ _) = N ◁ (f ≫ q) ≫ g₁ ∧
      M.ι ▷ Δ[1] ▷ Z ≫ MonoidalClosed.uncurry (f ≫ pullback.fst _ _) = M' ◁ (f ≫ q) ≫
        CartesianMonoidalCategory.lift (fst M' K ≫ fst _ _)
          (CartesianMonoidalCategory.lift (snd M' K) (fst M' K ≫ snd _ _)) ≫ g₂ ∧
      MonoidalClosed.uncurry (f ≫ pullback.fst _ _) ≫ π =
        T ◁ (f ≫ q) ≫ CartesianMonoidalCategory.lift (snd T K) (fst T K ≫ snd _ _) ≫ H := by
    intro Z f
    have c := f ≫= pullback.condition (f := CartesianMonoidalCategory.lift r₀
      (CartesianMonoidalCategory.lift rM rπ))
    simp only [← Category.assoc, comp_lift] at c
    have c₀ := congrArg (· ≫ fst _ _) c
    have cM := congrArg (· ≫ snd _ _ ≫ fst _ _) c
    have cπ := congrArg (· ≫ snd _ _ ≫ snd _ _) c
    simp only [Category.assoc, lift_fst, lift_snd_assoc, lift_snd] at c₀ cM cπ
    refine ⟨?_, ?_, ?_⟩
    · rw [← MonoidalClosed.uncurry_pre_app, Category.assoc]
      refine (congrArg MonoidalClosed.uncurry c₀).trans ?_
      rw [← Category.assoc, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    · rw [← MonoidalClosed.uncurry_pre_app, Category.assoc]
      refine (congrArg MonoidalClosed.uncurry cM).trans ?_
      rw [← Category.assoc, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    · rw [← MonoidalClosed.uncurry_natural_right, Category.assoc]
      refine (congrArg MonoidalClosed.uncurry cπ).trans ?_
      rw [← Category.assoc, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  have hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {a σ} sq => ?_⟩
    let G : T ⊗ (∂Δ[n] : SSet.{u}) ⟶ R := MonoidalClosed.uncurry (a ≫ pullback.fst _ _)
    obtain ⟨a₀, aM, aπ⟩ := hget a
    rw [sq.w] at a₀ aM aπ
    let B : SSet.{u} := Δ[n]
    let r : N ⊗ ((∂Δ[n] : SSet.{u}) ⊗ Δ[1]) ⟶ T ⊗ (∂Δ[n] : SSet.{u}) :=
      CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.lift (fst _ _) (snd _ _ ≫ snd _ _)) (snd _ _ ≫ fst _ _)
    have sqP := ((Subcomplex.unionProd.isPushout (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)
      Λ[1, 0]).map (tensorLeft N))
    obtain ⟨k, hk₁, hk₂⟩ : ∃ k : N ⊗ (prismRim n : SSet.{u}) ⟶ R,
        N ◁ Subcomplex.unionProd.ι₁ _ _ ≫ k = N ◁ (fst _ _ ≫ σ) ≫ g₁ ∧
        N ◁ Subcomplex.unionProd.ι₂ _ _ ≫ k = r ≫ G := by
      refine ⟨sqP.desc _ _ ?_, sqP.inl_desc _ _ _, sqP.inr_desc _ _ _⟩
      ext d ⟨m, b, t⟩
      refine Eq.trans (congrArg (fun φ : N ⊗ (∂Δ[n] : SSet.{u}) ⟶ R => φ.app d (m, b)) a₀).symm ?_
      refine congrArg (fun e => G.app d ((m, e), b)) ?_
      exact (congrArg (fun φ : (Λ[1, 0] : SSet.{u}) ⟶ Δ[1] => φ.app d t) horn_one_zero_ι).symm
    obtain ⟨g, hg₁, hg₂, hg⟩ := hπ.isOrth_prismRim n (σ ▷ Δ[1] ≫ H) (fun v => by
        rw [lift_whiskerRight_assoc, const_comp]
        exact hH _) M k ((M : SSet.{u}) ◁ σ ▷ Δ[1] ≫ g₂)
      (sqP.hom_ext
        (by
          ext d ⟨m, b, t⟩
          refine (congrArg (π.app d) (congrArg (fun φ : N ⊗ (B ⊗ (Λ[1, 0] : SSet.{u})) ⟶ R =>
            φ.app d (m, (b, t))) hk₁)).trans ?_
          refine (congrArg (fun φ : N ⊗ K ⟶ C => φ.app d (m, σ.app d b)) h₁).trans ?_
          refine congrArg (fun e => H.app d (σ.app d b, e)) ?_
          exact (congrArg (fun φ : (Λ[1, 0] : SSet.{u}) ⟶ Δ[1] => φ.app d t) horn_one_zero_ι).symm)
        (by
          ext d ⟨m, b, t⟩
          refine (congrArg (π.app d) (congrArg (fun φ : N ⊗ ((∂Δ[n] : SSet.{u}) ⊗ Δ[1]) ⟶ R =>
            φ.app d (m, (b, t))) hk₂)).trans ?_
          exact congrArg (fun φ : T ⊗ (∂Δ[n] : SSet.{u}) ⟶ C => φ.app d ((m, t), b)) aπ))
      (by rw [Category.assoc, h₂, whiskerLeft_snd_assoc])
      (((Subcomplex.unionProd.isPushout (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)
        Λ[1, 0]).map (tensorLeft (M : SSet.{u}))).hom_ext
        (by
          ext d ⟨m, b, t⟩
          refine (congrArg (fun φ : N ⊗ (B ⊗ (Λ[1, 0] : SSet.{u})) ⟶ R =>
            φ.app d (m.1, (b, t))) hk₁).trans ?_
          refine (congrArg (fun φ : (M : SSet.{u}) ⊗ K ⟶ R => φ.app d (m, σ.app d b)) h).trans ?_
          refine congrArg (fun e => g₂.app d (m, (σ.app d b, e))) ?_
          exact (congrArg (fun φ : (Λ[1, 0] : SSet.{u}) ⟶ Δ[1] => φ.app d t) horn_one_zero_ι).symm)
        (by
          ext d ⟨m, b, t⟩
          refine (congrArg (fun φ : N ⊗ ((∂Δ[n] : SSet.{u}) ⊗ Δ[1]) ⟶ R =>
            φ.app d (m.1, (b, t))) hk₂).trans ?_
          exact congrArg (fun φ : M' ⊗ (∂Δ[n] : SSet.{u}) ⟶ R => φ.app d ((m, t), b)) aM))
    obtain ⟨l, hl, hlG⟩ := hmk σ (CartesianMonoidalCategory.lift (fst T B ≫ fst _ _)
        (CartesianMonoidalCategory.lift (snd T B) (fst T B ≫ snd _ _)) ≫ g)
      (by
        ext d ⟨m, b⟩
        refine (congrArg (fun φ : N ⊗ (prismRim n : SSet.{u}) ⟶ R => φ.app d (m,
          (Subcomplex.unionProd.ι₁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) Λ[1, 0]).app d
            (b, (SSet.const hornZeroVertex : (Δ[n] : SSet.{u}) ⟶ _).app d b))) hg₁).trans ?_
        exact congrArg (fun φ : N ⊗ (B ⊗ (Λ[1, 0] : SSet.{u})) ⟶ R =>
          φ.app d (m, (b, (SSet.const hornZeroVertex : B ⟶ _).app d b))) hk₁)
      (by
        ext d ⟨⟨m, t⟩, b⟩
        exact congrArg (fun φ : (M : SSet.{u}) ⊗ (B ⊗ Δ[1]) ⟶ R => φ.app d (m, (b, t))) hg₂)
      (by
        ext d ⟨⟨m, t⟩, b⟩
        exact congrArg (fun φ : N ⊗ (B ⊗ Δ[1]) ⟶ C => φ.app d (m, (b, t))) hg)
    refine ⟨⟨⟨l, pullback.hom_ext ?_ ?_, hl⟩⟩⟩
    · refine MonoidalClosed.uncurry_injective ?_
      rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hlG]
      ext d ⟨⟨m, t⟩, b⟩
      refine (congrArg (fun φ : N ⊗ (prismRim n : SSet.{u}) ⟶ R => φ.app d (m,
        (Subcomplex.unionProd.ι₂ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) Λ[1, 0]).app d (b, t)))
        hg₁).trans ?_
      exact congrArg (fun φ : N ⊗ ((∂Δ[n] : SSet.{u}) ⊗ Δ[1]) ⟶ R => φ.app d (m, (b, t))) hk₂
    · rw [Category.assoc]
      exact (congrArg (_ ≫ ·) hl).trans sq.w.symm
  -- a section
  have := hq (⊥ : K.Subcomplex).ι inferInstance
  let e : ((⊥ : K.Subcomplex) : SSet.{u}) ⟶ E :=
    { app := fun d => ↾fun x => x.2.elim
      naturality := fun d d' φ => ConcreteCategory.hom_ext _ _ fun x => x.2.elim }
  have sq : CommSq e (⊥ : K.Subcomplex).ι q (𝟙 K) :=
    ⟨hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => x.2.elim⟩
  obtain ⟨a₀, aM, aπ⟩ := hget sq.lift
  rw [sq.fac_right] at a₀ aM aπ
  refine ⟨CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (fst N _) (snd N _ ≫ snd _ _)) (snd N _ ≫ fst _ _) ≫
      MonoidalClosed.uncurry (sq.lift ≫ pullback.fst _ _), ?_, ?_, ?_⟩
  · ext d ⟨n, k⟩
    exact congrArg (fun φ : N ⊗ K ⟶ R => φ.app d (n, k)) a₀
  · ext d ⟨m, k, t⟩
    exact congrArg (fun φ : M' ⊗ K ⟶ R => φ.app d ((m, t), k)) aM
  · ext d ⟨n, k, t⟩
    exact congrArg (fun φ : T ⊗ K ⟶ C => φ.app d ((n, t), k)) aπ

end InfinityCat
