import Canon.AlgebraicTopology.Quasicategory.ExactFunctor
import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.Lemmas.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.FunctorSmallColimits
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.StronglyFinal
import Canon.Lemmas.SSet.FunctorComplexVertex
import Canon.Lemmas.InfinityCat.TerminalTransformation

/-!
# Finite colimits of right exact functors

Let `E` be a quasicategory with finite colimits.  Colimits of maps `D ⟶ E` of a finite shape are
taken vertex by vertex, and a colimit of right exact maps is right exact.  So the right exact maps
span a full subcategory of all maps in which finite colimits exist and are taken vertex by vertex.
This is one of the two steps in the stability of Ind-categories of stable quasicategories (Lurie,
*Higher algebra*, Proposition 1.1.3.6).

## Main definitions and results

* `SSet.rightExactFunctors D E`: the full simplicial subset of the right exact maps.
* `InfinityCat.isRightExact_iff_isColimitCocone`: right exactness read on cylinders.
* `InfinityCat.isRightExact_of_isColimitCocone`: colimits of right exact maps are right exact.
* `InfinityCat.exists_isColimitCocone_rightExactFunctors`: their finite colimits exist.
* `InfinityCat.exists_isZeroVertex_rightExactFunctors`: they have a zero object when `D` has one.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet

/-- The full simplicial subset of the maps `D ⟶ E` on the right exact ones. -/
noncomputable abbrev rightExactFunctors (D E : SSet.{u}) : ((ihom D).obj E).Subcomplex :=
  InfinityCat.fullSubcomplex _ {G | IsRightExact (homOfVertex G)}

end SSet

namespace InfinityCat

variable {D E L : SSet.{u}}

/-- In a quasicategory with finite colimits every finite diagram has a colimit cylinder. -/
theorem hasColimitsOfShape_of_hasFiniteColimits [Quasicategory E] (hE : SSet.HasFiniteColimits E)
    (K : SSet.{u}) [K.Finite] : HasColimitsOfShape K E := fun p => by
  obtain ⟨c, hc⟩ := hE K p
  exact ⟨coconeCylinder c, coconeApex c, ι₀_coconeCylinder c, isColimitCocone_of_sset hc⟩

variable [Quasicategory D] [Quasicategory E]

/-- A map is right exact exactly when it carries finite colimit cylinders to colimit
cylinders. -/
theorem isRightExact_iff_isColimitCocone (F : D ⟶ E) :
    IsRightExact F ↔ ∀ (K : SSet.{u}) [K.Finite] (h : K ⊗ Δ[1] ⟶ D) (x : D _⦋0⦌),
      IsColimitCocone h x → IsColimitCocone (h ≫ F) (F.app _ x) := by
  constructor
  · intro hF K _ h x hh
    obtain ⟨c, hc, hx⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
    have e := (mapsToColimit_iff_isColimitCocone F c).1
      (hF K _ c (IsColimitCocone.sset (by rw [hc, hx]; exact hh)))
    rwa [hc, hx] at e
  · intro hF K _ p c hc
    exact (mapsToColimit_iff_isColimitCocone F c).2 (hF K _ _ (isColimitCocone_of_sset hc))

/-- **A colimit of right exact maps is right exact**, when it is taken pointwise. -/
theorem isRightExact_of_isColimitCocone_pointwise (hE : SSet.HasFiniteColimits E)
    (hL : HasColimitsOfShape L E)
    {h : L ⊗ Δ[1] ⟶ (ihom D).obj E} {x : ((ihom D).obj E) _⦋0⦌} (hh : IsColimitCocone h x)
    (hl : ∀ l : L _⦋0⦌, IsRightExact (homOfVertex ((ι₀ ≫ h).app _ l))) :
    IsRightExact (homOfVertex x) := by
  let H : (L ⊗ D) ⊗ Δ[1] ⟶ E :=
    lift (fst _ _ ≫ snd L D) (lift (fst _ _ ≫ fst L D) (snd _ _)) ≫ MonoidalClosed.uncurry h
  have H₁ : ι₁ ≫ H = snd L D ≫ homOfVertex x := by
    have e : homOfVertex x = lift (𝟙 D) (stdSimplex.isTerminalObj₀.from D) ≫
        MonoidalClosed.uncurry (SSet.const x) := by
      rw [homOfVertex, SSet.yonedaEquiv_symm_zero]
    have e' := congrArg MonoidalClosed.uncurry hh.1
    rw [MonoidalClosed.uncurry_natural_left] at e'
    rw [e]
    have e'' : MonoidalClosed.uncurry (SSet.const x : L ⟶ (ihom D).obj E) =
        D ◁ stdSimplex.isTerminalObj₀.from L ≫
          MonoidalClosed.uncurry (SSet.const x : (Δ[0] : SSet.{u}) ⟶ (ihom D).obj E) := by
      rw [← MonoidalClosed.uncurry_natural_left, comp_const]
    rw [e''] at e'
    ext d ⟨l, y⟩
    exact congrArg (fun φ : D ⊗ L ⟶ E => φ.app d (y, l)) e'
  have hH : ∀ d : D _⦋0⦌, lift (𝟙 L) (SSet.const d) ▷ Δ[1] ≫ H = h ≫ SSet.evalAt E d :=
    fun d => by
      rw [comp_evalAt]
      ext m ⟨l, t⟩
      rfl
  have hcol : ∀ d : D _⦋0⦌,
      IsColimitCocone (lift (𝟙 L) (SSet.const d) ▷ Δ[1] ≫ H) ((homOfVertex x).app _ d) :=
    fun d => by
      have e : (SSet.evalAt E d).app _ x = (homOfVertex x).app _ d := by
        have e' := homOfVertex_app_app (SSet.const x : (Δ[0] : SSet.{u}) ⟶ (ihom D).obj E)
          (stdSimplex.obj₀Equiv.symm 0) d
        rw [const_comp, SSet.const_app_vertex, SSet.const_app_vertex] at e'
        exact e'.symm
      rw [hH, ← e]
      exact hh.evalAt (fun k => hL _) d
  rw [isRightExact_iff_isColimitCocone]
  intro K _ c d₀ hc
  refine isColimitCocone_comp_of_colimitFamily H₁ hcol hc.1 (fun l => ?_)
    (hasColimitsOfShape_of_hasFiniteColimits hE K _)
  have e : lift (SSet.const l) (𝟙 D) ≫ ι₀ ≫ H = homOfVertex ((ι₀ ≫ h).app _ l) := by
    rw [homOfVertex_app_eq, MonoidalClosed.uncurry_natural_left]
    ext m y
    rfl
  rw [e]
  exact (isRightExact_iff_isColimitCocone _).1 (hl l) K c d₀ hc

/-- **A finite colimit of right exact maps is right exact.** -/
theorem isRightExact_of_isColimitCocone (hE : SSet.HasFiniteColimits E) [L.Finite]
    {h : L ⊗ Δ[1] ⟶ (ihom D).obj E} {x : ((ihom D).obj E) _⦋0⦌} (hh : IsColimitCocone h x)
    (hl : ∀ l : L _⦋0⦌, IsRightExact (homOfVertex ((ι₀ ≫ h).app _ l))) :
    IsRightExact (homOfVertex x) :=
  isRightExact_of_isColimitCocone_pointwise hE (hasColimitsOfShape_of_hasFiniteColimits hE L) hh hl

/-- A finite diagram of right exact maps has a colimit among them, taken vertex by vertex. -/
theorem exists_isColimitCocone_rightExactFunctors (hE : SSet.HasFiniteColimits E) (K : SSet.{u})
    [K.Finite] (p : K ⟶ (rightExactFunctors D E : SSet.{u})) :
    ∃ (h : K ⊗ Δ[1] ⟶ (rightExactFunctors D E : SSet.{u}))
      (x : (rightExactFunctors D E : SSet.{u}) _⦋0⦌),
      ι₀ ≫ h = p ∧ IsColimitCocone h x ∧
        IsColimitCocone (h ≫ (rightExactFunctors D E).ι) x.1 ∧
          ∀ d : D _⦋0⦌, IsColimitCocone (h ≫ (rightExactFunctors D E).ι ≫ SSet.evalAt E d)
            ((SSet.evalAt E d).app _ x.1) := by
  obtain ⟨h, x, h₀, hh, hd⟩ := exists_isColimitCocone_evalAt
    (p ≫ (rightExactFunctors D E).ι)
    (fun d => hasColimitsOfShape_of_hasFiniteColimits hE K _)
  have hl : ∀ l : K _⦋0⦌, IsRightExact (homOfVertex ((ι₀ ≫ h).app _ l)) := fun l => by
    rw [h₀]
    exact (vertex_mem_fullSubcomplex_iff _).1 (p.app _ l).2
  have hx : x ∈ (rightExactFunctors D E).obj (op ⦋0⦌) :=
    (vertex_mem_fullSubcomplex_iff x).2 (isRightExact_of_isColimitCocone hE hh hl)
  have hrange : Subcomplex.range h ≤ rightExactFunctors D E := by
    refine range_le_fullSubcomplex h fun y => ?_
    obtain ⟨k, t⟩ := y
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · change IsRightExact (homOfVertex (h.app _ (k, _)))
      rw [← ι₀_app_zero]
      exact hl k
    · change IsRightExact (homOfVertex (h.app _ (k, _)))
      rw [← ι₁_app_zero]
      change IsRightExact (homOfVertex ((ι₁ ≫ h).app _ k))
      rw [hh.1, SSet.const_app_vertex]
      exact (vertex_mem_fullSubcomplex_iff x).1 hx
  refine ⟨Subcomplex.lift h hrange, ⟨x, hx⟩, ?_, ?_, ?_, fun d => ?_⟩
  · rw [← cancel_mono (rightExactFunctors D E).ι, Category.assoc, Subcomplex.lift_ι, h₀]
  · exact isColimitCocone_of_comp_fullSubcomplex_ι _ _ (by rwa [Subcomplex.lift_ι])
  · rwa [Subcomplex.lift_ι]
  · rw [Subcomplex.lift_ι_assoc]
    exact hd d

/-- The right exact maps have finite colimits. -/
theorem hasFiniteColimits_rightExactFunctors (hE : SSet.HasFiniteColimits E) :
    SSet.HasFiniteColimits (rightExactFunctors D E : SSet.{u}) := fun K _ p => by
  obtain ⟨h, x, h₀, hh, -, -⟩ := exists_isColimitCocone_rightExactFunctors hE K p
  obtain ⟨c, hc, hx⟩ := exists_coconeCylinder_eq (p := p) h x h₀ hh.1
  exact ⟨c, IsColimitCocone.sset (by rw [hc, hx]; exact hh)⟩

/-- A map all whose values are initial is right exact, and initial among all maps. -/
theorem isRightExact_and_isStronglyInitial_of_values (hE : SSet.HasFiniteColimits E)
    {G : ((ihom D).obj E) _⦋0⦌}
    (hG : ∀ d, IsStronglyInitial ((SSet.evalAt E d).app _ G)) :
    IsRightExact (homOfVertex G) ∧ IsStronglyInitial G := by
  let K : SSet.{u} := (∂Δ[0] : SSet.{u})
  have : IsEmpty (K _⦋0⦌) := ⟨fun x => x.2 (fun i => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩)⟩
  have : IsEmpty ((K ⊗ Δ[1]) _⦋0⦌) :=
    inferInstanceAs (IsEmpty (K _⦋0⦌ × (Δ[1] : SSet.{u}) _⦋0⦌))
  obtain ⟨h⟩ := nonempty_hom_of_isEmpty (X := K ⊗ Δ[1]) ((ihom D).obj E)
  have hh : IsColimitCocone h G := isColimitCocone_of_evalAt (hom_ext_of_isEmpty_vertex _ _)
    fun d => (isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _).2 (hG d)
  exact ⟨isRightExact_of_isColimitCocone hE hh isEmptyElim,
    (isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _).1 hh⟩

/-- A right exact map carries initial objects to initial objects. -/
theorem isStronglyInitial_app_of_isRightExact {F : D ⟶ E} (hF : IsRightExact F) {z : D _⦋0⦌}
    (hz : IsStronglyInitial z) : IsStronglyInitial (F.app _ z) := by
  let K : SSet.{u} := (∂Δ[0] : SSet.{u})
  have : IsEmpty (K _⦋0⦌) := ⟨fun x => x.2 (fun i => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩)⟩
  have : IsEmpty ((K ⊗ Δ[1]) _⦋0⦌) :=
    inferInstanceAs (IsEmpty (K _⦋0⦌ × (Δ[1] : SSet.{u}) _⦋0⦌))
  obtain ⟨h⟩ := nonempty_hom_of_isEmpty (X := K ⊗ Δ[1]) D
  exact (isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _).1
    ((isRightExact_iff_isColimitCocone F).1 hF K h z
      ((isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _).2 hz))

/-- An initial object lying in a full subcategory is initial there. -/
theorem isStronglyInitial_of_val {C : SSet.{u}} {P : Set (C _⦋0⦌)}
    {x : (InfinityCat.fullSubcomplex C P : SSet.{u}) _⦋0⦌} (hx : IsStronglyInitial x.1) :
    IsStronglyInitial x := by
  let K : SSet.{u} := (∂Δ[0] : SSet.{u})
  have : IsEmpty (K _⦋0⦌) := ⟨fun x => x.2 (fun i => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩)⟩
  have : IsEmpty ((K ⊗ Δ[1]) _⦋0⦌) :=
    inferInstanceAs (IsEmpty (K _⦋0⦌ × (Δ[1] : SSet.{u}) _⦋0⦌))
  obtain ⟨h⟩ := nonempty_hom_of_isEmpty (X := K ⊗ Δ[1]) (InfinityCat.fullSubcomplex C P : SSet.{u})
  exact (isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _).1
    (isColimitCocone_of_comp_fullSubcomplex_ι h x
      ((isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _).2 hx))

/-- A map on the two ends of a cylinder. -/
theorem exists_ends {K X : SSet.{u}} (a b : K ⟶ X) :
    ∃ f : (((⊥ : K.Subcomplex).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)) : SSet.{u}) ⟶ X,
      (∀ d y, y.1.2 = endSimplex d 0 → f.app d y = a.app d y.1.1) ∧
        (∀ d y, y.1.2 = endSimplex d 1 → f.app d y = b.app d y.1.1) := by
  have : IsEmpty ((((⊥ : K.Subcomplex) : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) := ⟨fun y => y.1.2⟩
  have : IsEmpty (((⊥ : K.Subcomplex) : SSet.{u}) _⦋0⦌) := ⟨fun y => y.2⟩
  obtain ⟨G⟩ := nonempty_hom_of_isEmpty (X := ((⊥ : K.Subcomplex) : SSet.{u}) ⊗ Δ[1]) X
  obtain ⟨f, h₀, h₁, -⟩ := exists_glueEnds (S := (⊥ : K.Subcomplex)) (G := G) (g₀ := a) (g₁ := b)
    (hom_ext_of_isEmpty_vertex _ _) (hom_ext_of_isEmpty_vertex _ _)
  exact ⟨f, h₀, h₁⟩

/-- Two maps are joined by a homotopy when the first takes initial values. -/
theorem exists_homotopy_of_isStronglyInitial_values {K X : SSet.{u}} [Quasicategory X]
    (a b : K ⟶ X) (ha : ∀ k, IsStronglyInitial (a.app _ k)) :
    ∃ l : K ⊗ Δ[1] ⟶ X, ι₀ ≫ l = a ∧ ι₁ ≫ l = b := by
  obtain ⟨f, hf₀, hf₁⟩ := exists_ends a b
  let A := (⊥ : K.Subcomplex).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hA : ∀ y : (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌, y ∈ A.obj (op ⦋0⦌) := fun y =>
    (Subcomplex.mem_unionProd_iff _ _ y).2 (Or.inl
      ((boundary_obj_eq_univ 0 1 Nat.one_pos).symm ▸ Set.mem_univ y.2))
  obtain ⟨l, hl, -⟩ := IsInitialOver.exists_extension (π := stdSimplex.isTerminalObj₀.from X) A hA f
    (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _) fun n y _ hy => by
      intro m σ τ _ hσ
      have e : ((K ⊗ Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op y).2 =
          endSimplex (op ⦋0⦌) 0 := SSet.stdSimplex.ext _ _ fun _ => by
        have hs : Function.Surjective (stdSimplex.asOrderHom y.2) := by
          by_contra h
          exact hy ((Subcomplex.mem_unionProd_iff _ _ y).2 (Or.inl h))
        obtain ⟨i, hi⟩ := hs 0
        exact le_antisymm (((stdSimplex.asOrderHom y.2).monotone (Fin.zero_le i)).trans hi.le)
          (Fin.zero_le _)
      obtain ⟨t, ht⟩ := ha _ m σ (hσ.trans (hf₀ _ ⟨_, hA _⟩ e))
      exact ⟨t, ht, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  refine ⟨l, ?_, ?_⟩
  · ext d k
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hl d) ⟨(k, endSimplex d 0),
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _
        (by simp [boundary_obj_eq_univ])))⟩).trans (hf₀ d _ rfl)
  · ext d k
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hl d) ⟨(k, endSimplex d 1),
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _
        (by simp [boundary_obj_eq_univ])))⟩).trans (hf₁ d _ rfl)

omit [Quasicategory D] [Quasicategory E] in
/-- A quasicategory contracts onto each of its final objects. -/
theorem exists_homotopy_const_of_isStronglyFinal {z : D _⦋0⦌} (hz : IsStronglyFinal z) :
    ∃ l : D ⊗ Δ[1] ⟶ D, ι₀ ≫ l = 𝟙 D ∧ ι₁ ≫ l = SSet.const z := by
  obtain ⟨f, hf₀, hf₁⟩ := exists_ends (𝟙 D) (SSet.const z)
  let A := (⊥ : D.Subcomplex).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hA : ∀ y : (D ⊗ Δ[1] : SSet.{u}) _⦋0⦌, y ∈ A.obj (op ⦋0⦌) := fun y =>
    (Subcomplex.mem_unionProd_iff _ _ y).2 (Or.inl
      ((boundary_obj_eq_univ 0 1 Nat.one_pos).symm ▸ Set.mem_univ y.2))
  obtain ⟨l, hl, -⟩ := IsFinalOver.exists_extension (π := stdSimplex.isTerminalObj₀.from D) A hA f
    (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _) fun n y _ hy => by
      intro m σ τ _ hσ
      have e : ((D ⊗ Δ[1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op y).2 =
            endSimplex (op ⦋0⦌) 1 := SSet.stdSimplex.ext _ _ fun _ => by
        have hs : Function.Surjective (stdSimplex.asOrderHom y.2) := by
          by_contra h
          exact hy ((Subcomplex.mem_unionProd_iff _ _ y).2 (Or.inl h))
        obtain ⟨i, hi⟩ := hs 1
        exact le_antisymm (Fin.le_last _)
          (hi.symm.le.trans ((stdSimplex.asOrderHom y.2).monotone (Fin.le_last i)))
      obtain ⟨t, ht⟩ := hz m σ ((hσ.trans (hf₁ _ ⟨_, hA _⟩ e)).trans (SSet.const_app_vertex _ _))
      exact ⟨t, ht, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  refine ⟨l, ?_, ?_⟩
  · ext d k
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hl d) ⟨(k, endSimplex d 0),
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _
        (by simp [boundary_obj_eq_univ])))⟩).trans (hf₀ d _ rfl)
  · ext d k
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hl d) ⟨(k, endSimplex d 1),
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _
        (by simp [boundary_obj_eq_univ])))⟩).trans (hf₁ d _ rfl)

/-- **The right exact maps out of a quasicategory with a zero object have a zero object.** -/
theorem exists_isZeroVertex_rightExactFunctors (hE : SSet.HasFiniteColimits E)
    (hD : ∃ z, IsZeroVertex D z) : ∃ v, IsZeroVertex (rightExactFunctors D E : SSet.{u}) v := by
  obtain ⟨z, hzi, hzt⟩ := hD
  -- the initial object of `E` and the constant map at it
  have : IsEmpty ((∂Δ[0] : SSet.{u}) _⦋0⦌) :=
    ⟨fun x => x.2 (fun i => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩)⟩
  obtain ⟨i, hi⟩ := (hasColimitsOfShape_iff_exists_isStronglyInitial_of_isEmpty
    (K := (∂Δ[0] : SSet.{u}))).1 (hasColimitsOfShape_of_hasFiniteColimits hE _)
  let g : ((ihom D).obj E) _⦋0⦌ := diagramVertex (SSet.const i)
  have hg : IsRightExact (homOfVertex g) ∧ IsStronglyInitial g :=
    isRightExact_and_isStronglyInitial_of_values hE fun d => by
      rw [SSet.evalAt_app_diagramVertex, SSet.const_app_vertex]
      exact hi
  let v : (rightExactFunctors D E : SSet.{u}) _⦋0⦌ := ⟨g, (vertex_mem_fullSubcomplex_iff g).2 hg.1⟩
  have hv : IsStronglyInitial v := isStronglyInitial_of_val hg.2
  refine ⟨v, hv.isHomInitial, ?_⟩
  -- precomposition with the contraction of `D` onto its zero object
  obtain ⟨θ, hθ₀, hθ₁⟩ := exists_homotopy_const_of_isStronglyFinal
    ((isStronglyFinal_iff_isHomTerminal z).2 hzt)
  let ev : D ⊗ (rightExactFunctors D E : SSet.{u}) ⟶ E :=
    D ◁ (rightExactFunctors D E).ι ≫ (ihom.ev D).app E
  let A : (rightExactFunctors D E : SSet.{u}) ⊗ Δ[1] ⟶ (ihom D).obj E :=
    MonoidalClosed.curry (lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ θ) (snd _ _ ≫ fst _ _) ≫ ev)
  have hA₀ : ι₀ ≫ A = (rightExactFunctors D E).ι := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_eq]
    ext m ⟨d, G⟩
    exact congrArg (fun d' => ev.app m (d', G)) (congrArg (fun φ : D ⟶ D => φ.app m d) hθ₀)
  have hval : ∀ (G : (rightExactFunctors D E : SSet.{u}) _⦋0⦌) (d : D _⦋0⦌),
      (SSet.evalAt E d).app _ ((ι₁ ≫ A).app _ G) = (homOfVertex G.1).app _ z := by
    intro G d
    have eG : homOfVertex G.1 = lift (𝟙 D) (SSet.const G) ≫ ev :=
      (homOfVertex_app_eq (rightExactFunctors D E).ι G).trans
        (congrArg (lift (𝟙 D) (SSet.const G) ≫ ·) (MonoidalClosed.uncurry_eq _))
    have el : lift (𝟙 D) (SSet.const G) ≫ D ◁ ι₁ ≫
        lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ θ) (snd _ _ ≫ fst _ _) =
          SSet.const z ≫ lift (𝟙 D) (SSet.const G) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · ext m x
        exact congrArg (fun φ : D ⟶ D => φ.app m x) hθ₁
      · simp only [Category.assoc, lift_snd, SSet.comp_const]
        ext m x
        rfl
    refine (homOfVertex_app_app (ι₁ ≫ A) G d).symm.trans ?_
    rw [homOfVertex_app_eq, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      reassoc_of% el, ← eG, NatTrans.comp_app_apply, SSet.const_app_vertex]
  have hrex : ∀ G, IsRightExact (homOfVertex ((ι₁ ≫ A).app _ G)) ∧
      IsStronglyInitial ((ι₁ ≫ A).app _ G) := fun G =>
    isRightExact_and_isStronglyInitial_of_values hE fun d => by
      rw [hval]
      exact isStronglyInitial_app_of_isRightExact ((vertex_mem_fullSubcomplex_iff G.1).1 G.2)
        (isStronglyInitial_of_isHomInitial hzi)
  have hrange : Subcomplex.range A ≤ rightExactFunctors D E := by
    refine range_le_fullSubcomplex A fun y => ?_
    obtain ⟨G, t⟩ := y
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · change IsRightExact (homOfVertex (A.app _ (G, _)))
      rw [← ι₀_app_zero]
      change IsRightExact (homOfVertex ((ι₀ ≫ A).app _ G))
      rw [hA₀]
      exact (vertex_mem_fullSubcomplex_iff G.1).1 G.2
    · change IsRightExact (homOfVertex (A.app _ (G, _)))
      rw [← ι₁_app_zero]
      exact (hrex G).1
  let a := Subcomplex.lift A hrange
  have ha₀ : ι₀ ≫ a = 𝟙 _ := by
    rw [← cancel_mono (rightExactFunctors D E).ι, Category.assoc, Subcomplex.lift_ι, hA₀,
      Category.id_comp]
  obtain ⟨b, hb₀, hb₁⟩ := exists_homotopy_of_isStronglyInitial_values (ι₁ ≫ a) (SSet.const v)
    fun G => isStronglyInitial_of_val (hrex G).2
  obtain ⟨H, H₀, H₁, -⟩ := MapEdge.exists_cls_eq
    (MapEdge.cls a ha₀ rfl ≫ MapEdge.cls b hb₀ hb₁)
  exact isHomTerminal_of_isHomInitial_of_transformation hv.isHomInitial H H₀ H₁

end InfinityCat
