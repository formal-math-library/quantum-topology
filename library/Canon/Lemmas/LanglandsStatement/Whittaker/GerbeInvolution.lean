import Canon.LanglandsStatement.HalfTwist
import Canon.Lemmas.DerivedGeometry.ClassicalDeRham.CentreSign
import Canon.Lemmas.InfinityCat.CompactRetract
import Canon.Lemmas.InfinityCat.Stable.IdempotentCompleteStable

/-!
# Half-twisted crystals as the minus part of an involution

The automorphism `-1` of the gerbe of square roots is a natural involution of the identity of the
homotopy category of crystals on it.  The half-twisted crystals are those on which it is minus
one.  They are closed under retracts and colimits and every crystal has a half-twisted summand
through which all maps from and to half-twisted crystals factor.

## Main results

* `LanglandsStatement.mem_halfTwisted_iff_involution`: the criterion;
* `LanglandsStatement.exists_halfTwisted_summand`: the projection;
* `LanglandsStatement.mem_halfTwisted_of_retract`,
  `LanglandsStatement.mem_halfTwisted_of_isColimitCocone`: closure;
* `LanglandsStatement.exists_halfTwisted_summand_isCardinalCompact`: the summand of a compact
  crystal is compact.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat InfinityFoundations

noncomputable section

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} (L : StackLine X)

/-- The action of `-1` as an element of the centre that is constant on algebras. -/
def gerbeCentre : (squareRootGerbe L).baseCenter :=
  ⟨(gerbeNeg L).hom, fun _ => X.p.map_id _⟩

omit [CharZero k] in
theorem gerbeCentre_mul_self : gerbeCentre L * gerbeCentre L = 1 :=
  Subtype.ext (gerbeNeg L).hom_inv_id

/-- The involution on the class of a crystal. -/
abbrev involutionClass (F : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌) :
    (SSet.hoObj F : hoFunctor.obj (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1})) ⟶
      SSet.hoObj F :=
  edgeHoClass (MonoidAction.actEdge (squareRootGerbe L).centreAction
    (squareRootGerbe L).lift_basePoint_centreAction (gerbeCentre L) F)

/-- The involution is natural. -/
theorem involutionClass_naturality
    {F G : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌}
    (f : (SSet.hoObj F : hoFunctor.obj (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1})) ⟶
      SSet.hoObj G) : f ≫ involutionClass L G = involutionClass L F ≫ f := by
  have := (StableSheaves.isStableCategory_qcoh (squareRootGerbe L).deRham).quasicategory
  exact ((squareRootGerbe L).hoCentre (gerbeCentre L)).naturality f

/-- The involution squares to the identity. -/
theorem involutionClass_comp_self
    (F : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌) :
    involutionClass L F ≫ involutionClass L F = 𝟙 _ := by
  have := (StableSheaves.isStableCategory_qcoh (squareRootGerbe L).deRham).quasicategory
  have e : (squareRootGerbe L).hoCentre (gerbeCentre L) *
      (squareRootGerbe L).hoCentre (gerbeCentre L) = 1 := by
    rw [← map_mul, gerbeCentre_mul_self, map_one]
  exact (CatCenter.mul_app _ _ (Truncated.HomotopyCategory.mk F)).symm.trans
    (congrArg (fun z : CatCenter _ => z.app _) e)

/-- **Half-twisted crystals are those on which `-1` is minus one**, in the homotopy category. -/
theorem mem_halfTwisted_iff_involution
    [Preadditive (hoFunctor.obj (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}))]
    (F : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌) :
    F ∈ (halfTwisted L).obj (op ⦋0⦌) ↔ involutionClass L F = -𝟙 _ :=
  (vertex_mem_fullSubcomplex_iff F).trans
    (ClassicalPrestack.hoCentre_app_eq_neg_iff _ (gerbeCentre L) (gerbeCentre_mul_self L) F).symm

/-- A retract of a half-twisted crystal is half-twisted. -/
theorem mem_halfTwisted_of_retract
    {F G : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌}
    (r : Retract (SSet.hoObj F : hoFunctor.obj (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}))
      (SSet.hoObj G)) (hG : G ∈ (halfTwisted L).obj (op ⦋0⦌)) :
    F ∈ (halfTwisted L).obj (op ⦋0⦌) := by
  let _ := hoPreadditive (StableSheaves.isStableCategory_qcoh (squareRootGerbe L).deRham)
  rw [mem_halfTwisted_iff_involution] at hG ⊢
  calc involutionClass L F = (r.i ≫ r.r) ≫ involutionClass L F := by
        rw [r.retract, Category.id_comp]
    _ = r.i ≫ involutionClass L G ≫ r.r := by
        rw [Category.assoc, involutionClass_naturality]
    _ = -𝟙 _ := by
        rw [hG, Preadditive.neg_comp, Category.id_comp, Preadditive.comp_neg, r.retract]

/-- **Half-twisted crystals are closed under small colimits.** -/
theorem mem_halfTwisted_of_isColimitCocone {K : SSet.{u + 1}}
    {h : K ⊗ Δ[1] ⟶ (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1})}
    {x : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌}
    (hh : InfinityCat.IsColimitCocone h x)
    (hk : ∀ j, (ι₀ ≫ h).app _ j ∈ (halfTwisted L).obj (op ⦋0⦌)) :
    x ∈ (halfTwisted L).obj (op ⦋0⦌) := by
  have hS := StableSheaves.isStableCategory_qcoh (squareRootGerbe L).deRham
  have := hS.quasicategory
  let _ := hoPreadditive hS
  rw [mem_halfTwisted_iff_involution]
  exact MonoidAction.edgeHoClass_actEdge_eq_neg_of_isColimitCocone.{u, u + 1} _
    (squareRootGerbe L).lift_basePoint_centreAction hS
    (StableSheaves.exists_colimits_qcoh (squareRootGerbe L).deRham).1
    (Prestack.isIso_id_add_id (squareRootGerbe L).deRham) (gerbeCentre L)
    (gerbeCentre_mul_self L) hh fun j => (mem_halfTwisted_iff_involution L _).1 (hk j)

/-- **The half-twisted summand of a crystal**: maps from and to half-twisted crystals factor
through it. -/
theorem exists_halfTwisted_summand
    (F : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌) :
    ∃ (G : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌)
      (r : Retract
        (SSet.hoObj G : hoFunctor.obj (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}))
        (SSet.hoObj F)), G ∈ (halfTwisted L).obj (op ⦋0⦌) ∧
      ∀ H ∈ (halfTwisted L).obj (op ⦋0⦌),
        (∀ f : SSet.hoObj H ⟶ SSet.hoObj F, (f ≫ r.r) ≫ r.i = f) ∧
        ∀ g : SSet.hoObj F ⟶ SSet.hoObj H, r.r ≫ r.i ≫ g = g := by
  let Z := (squareRootGerbe L).deRham
  have : IsIdempotentComplete (hoFunctor.obj (Prestack.QCoh Z : SSet.{u + 1})) :=
    isIdempotentComplete_of_stable.{u, u + 1} (StableSheaves.isStableCategory_qcoh Z)
      (StableSheaves.exists_colimits_qcoh Z).1
  let _ := hoPreadditive (StableSheaves.isStableCategory_qcoh Z)
  let x : hoFunctor.obj (Prestack.QCoh Z : SSet.{u + 1}) := SSet.hoObj F
  let t : x ⟶ x := involutionClass L F
  have : IsIso (𝟙 x + 𝟙 x) := Prestack.isIso_id_add_id Z x
  let c : x ⟶ x := inv (𝟙 x + 𝟙 x)
  let d : x ⟶ x := 𝟙 x - t
  have ht : t ≫ t = 𝟙 x := involutionClass_comp_self L F
  have hd : d ≫ d = (𝟙 x + 𝟙 x) ≫ d := by
    simp only [d, Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.add_comp,
      Category.id_comp, Category.comp_id, ht]
    abel
  have hcd : d ≫ c = c ≫ d := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
    simp
  have he : (c ≫ d) ≫ c ≫ d = c ≫ d := by
    rw [Category.assoc, ← Category.assoc d c d, hcd, Category.assoc, hd,
      IsIso.inv_hom_id_assoc]
  obtain ⟨Y, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split x (c ≫ d) he
  obtain ⟨G, rfl⟩ : ∃ G : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌, SSet.hoObj G = Y :=
    ⟨Y.as.as, rfl⟩
  refine ⟨G, ⟨i, r, hir⟩, (mem_halfTwisted_iff_involution L G).2 ?_, fun H hH => ?_⟩
  · have htd : t ≫ (c ≫ d) = -(c ≫ d) := by
      rw [← hcd, ← Category.assoc, show t ≫ d = -d by
        simp [d, Preadditive.comp_sub, ht], Preadditive.neg_comp]
    have hr : t ≫ r = -r := by
      rw [← Category.comp_id r, ← hir, ← Category.assoc r, hri, ← Category.assoc, htd,
        Preadditive.neg_comp]
    have hn : r ≫ involutionClass L G = t ≫ r := involutionClass_naturality L r
    calc involutionClass L G = (i ≫ r) ≫ involutionClass L G := by
          rw [hir]; exact (Category.id_comp _).symm
      _ = -𝟙 _ := by rw [Category.assoc, hn, hr, Preadditive.comp_neg, hir]
  · rw [mem_halfTwisted_iff_involution] at hH
    refine ⟨fun f => ?_, fun g => ?_⟩
    · have hf : f ≫ t = -f := by
        rw [show f ≫ t = involutionClass L H ≫ f from involutionClass_naturality L f, hH,
          Preadditive.neg_comp, Category.id_comp]
      have hfd : f ≫ d = f ≫ (𝟙 x + 𝟙 x) := by
        simp [d, Preadditive.comp_sub, Preadditive.comp_add, hf]
        exact (Category.comp_id f).symm
      show (f ≫ r) ≫ i = f
      rw [Category.assoc, hri, ← hcd, ← Category.assoc, hfd, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id]
    · have hg : t ≫ g = -g := by
        rw [← show g ≫ involutionClass L H = t ≫ g from involutionClass_naturality L g, hH,
          Preadditive.comp_neg, Category.comp_id]
      have hdg : d ≫ g = (𝟙 x + 𝟙 x) ≫ g := by
        simp [d, Preadditive.sub_comp, Preadditive.add_comp, hg]
      show r ≫ i ≫ g = g
      rw [← Category.assoc, hri, Category.assoc, hdg, IsIso.inv_hom_id_assoc]

/-- The half-twisted summand of a compact crystal is compact. -/
theorem exists_halfTwisted_summand_isCardinalCompact {κ : Cardinal.{u}}
    {F : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌}
    (hF : SSet.IsCardinalCompact.{u} κ F) :
    ∃ (G : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌)
      (r : Retract
        (SSet.hoObj G : hoFunctor.obj (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}))
        (SSet.hoObj F)), G ∈ (halfTwisted L).obj (op ⦋0⦌) ∧ SSet.IsCardinalCompact.{u} κ G ∧
      ∀ H ∈ (halfTwisted L).obj (op ⦋0⦌),
        (∀ f : SSet.hoObj H ⟶ SSet.hoObj F, (f ≫ r.r) ≫ r.i = f) ∧
        ∀ g : SSet.hoObj F ⟶ SSet.hoObj H, r.r ≫ r.i ≫ g = g := by
  have := (StableSheaves.isStableCategory_qcoh (squareRootGerbe L).deRham).quasicategory
  obtain ⟨G, r, hG, h⟩ := exists_halfTwisted_summand L F
  exact ⟨G, r, hG, isCardinalCompact_of_retract r hF, h⟩

end LanglandsStatement

end
