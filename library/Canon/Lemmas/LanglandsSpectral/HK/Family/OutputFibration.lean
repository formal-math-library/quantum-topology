import Canon.Lemmas.LanglandsSpectral.HK.Family.OutputTriangles
import Canon.Lemmas.LanglandsSpectral.HK.Family.SpineExtends

/-!
# Families on correspondences whose spaces depend only on the output

Where the spaces over the operations depend only on the output, an object over the start of an
operator extends to a section over it that sends every edge to a coCartesian one, so the family on
correspondences is a coCartesian fibration: pushing is the inverse of pullback followed by the
tensor product.

## Main results

* `LanglandsSpectral.exists_coCartesian_section`
* `LanglandsSpectral.isCoCartesianFibration_proj_of_liftsAlongOutputs`
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.MarkedPair

noncomputable section

namespace LanglandsSpectral

/-- An extendable pair extends a marked map on the smaller member to the larger one. -/
theorem ExtendsFixing.exists_extension_between {X S C : SSet.{w}} {p : X ⟶ S} {v : C ⟶ S}
    {M : Set (C _⦋1⦌)} {d : ((⊥ : C.Subcomplex) : SSet.{w}) ⟶ X} {P Q : C.Subcomplex}
    (h : ExtendsFixing p v M d P Q) (f : (P : SSet.{w}) ⟶ X) (hf : f ≫ p = P.ι ≫ v)
    (hfM : ∀ e : (P : SSet.{w}) _⦋1⦌, e.1 ∈ M → IsCoCartesianEdge p (f.app _ e)) :
    ∃ F : (Q : SSet.{w}) ⟶ X, Subcomplex.homOfLE h.le ≫ F = f ∧ F ≫ p = Q.ι ≫ v ∧
      ∀ e : (Q : SSet.{w}) _⦋1⦌, e.1 ∈ M → IsCoCartesianEdge p (F.app _ e) := by
  let R := rim P Q (⊥ : (Δ[0] : SSet.{w}).Subcomplex)
  have hR : Subcomplex.range (R.ι ≫ fst C Δ[0]) ≤ P := by
    rintro d _ ⟨x, rfl⟩
    exact (mem_rim.1 x.2).2.resolve_left fun h => h
  obtain ⟨F, hF, hFf⟩ := h.extend Δ[0] ⊥ (Subcomplex.lift (R.ι ≫ fst C Δ[0]) hR ≫ f)
    ⟨by rw [Category.assoc, hf, Subcomplex.lift_ι_assoc, Category.assoc],
      fun e hM _ => hfM _ hM⟩
    fun _ _ h₀ => h₀.elim
  let toOver : (Q : SSet.{w}) ⟶ (over Δ[0] Q : SSet.{w}) :=
    Subcomplex.lift (lift Q.ι (SSet.stdSimplex.isTerminalObj₀.from _))
      (by rintro Δ _ ⟨x, rfl⟩; exact x.2)
  refine ⟨toOver ≫ F, ?_, ?_, fun e he => ?_⟩
  · ext d x
    exact hFf d ((lift Q.ι (SSet.stdSimplex.isTerminalObj₀.from _)).app d ⟨x.1, h.le _ x.2⟩)
      (mem_rim.2 ⟨h.le _ x.2, Or.inr x.2⟩)
  · rw [Category.assoc, hF.comp]
    rfl
  · refine hF.edge (toOver.app _ e) he ⟨SSet.stdSimplex.obj₀Equiv.symm 0, ?_⟩
    exact SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} [Quasicategory B]
  (hW : leftFibrations (lift ω β)) (hO : LiftsAlongOutputs ω β) (hp : IsCoCartesianFibration p)
  (hpart : HasPartitionExtensions p)

include hW hO hp hpart

variable (σ : ComposableArrows O 1)

omit hW hO hp hpart [Quasicategory B] in
/-- An object over the start of an operator is a section on the parts at the start that sends
every edge to a coCartesian one. -/
theorem exists_section_start
    {s₀ : partPoints ω (σ.whiskerLeft (SimplexCategory.δ (1 : Fin 2)).toOrderHom.monotone.functor) ⟶
      E}
    (hs₀ : IsCorrespondenceSection ω β p _ s₀) :
    ∃ g : ((levelsIn σ (LowerSet.Iic ({0} : Finset (Fin 2)))).preimage (pullback.fst _ ω) :
        (partPoints ω σ).Subcomplex).toSSet ⟶ E,
      g ≫ p = Subfunctor.ι _ ≫ partPoints.base ω β σ ∧
      (∀ e, IsCoCartesianEdge p (g.app (op ⦋1⦌) e)) ∧
      ∀ (Δ : SimplexCategoryᵒᵖ) (b : _), ∃ h,
        g.app Δ ⟨(partPoints.restrict ω σ (SimplexCategory.δ 1).toOrderHom).app Δ b, h⟩ =
          s₀.app Δ b := by
  let θ : Fin 1 →o Fin 2 := (SimplexCategory.δ (1 : Fin 2)).toOrderHom
  have hθ : Function.Injective θ := Fin.succAbove_right_injective
  let P : (partPoints ω σ).Subcomplex :=
    (levelsIn σ (LowerSet.Iic ({0} : Finset (Fin 2)))).preimage (pullback.fst _ ω)
  let φ := partPoints.restrict ω σ θ
  have hP : P = Subcomplex.range φ := by
    have h := image_partPoints_restrict ω (σ := σ) hθ Finset.univ
    rw [partLevels_univ, Subcomplex.image_top] at h
    refine Eq.trans ?_ h.symm
    rw [show (Finset.univ : Finset (Fin 1)).image θ = {0} by decide]
    rfl
  have : Mono φ := by
    rw [NatTrans.mono_iff_mono_app]
    exact fun Δ => (mono_iff_injective _).2 (restrict_app_injective ω σ hθ Δ)
  let g : (P : SSet.{w}) ⟶ E :=
    Subcomplex.homOfLE hP.le ≫ inv (Subfunctor.toRange φ) ≫ s₀
  have hg : ∀ (Δ : SimplexCategoryᵒᵖ) (b : _) (hb : φ.app Δ b ∈ P.obj Δ),
      g.app Δ ⟨φ.app Δ b, hb⟩ = s₀.app Δ b := fun Δ b hb => by
    have e : Subfunctor.toRange φ ≫ inv (Subfunctor.toRange φ) ≫ s₀ = s₀ :=
      IsIso.hom_inv_id_assoc _ _
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e Δ) b
  refine ⟨g, SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun ⟨z, hz⟩ => ?comp,
    fun ⟨z, hz⟩ => ?edge,
    fun Δ b => ⟨hP.ge _ ⟨b, rfl⟩, hg Δ b _⟩⟩
  case comp =>
    obtain ⟨b, rfl⟩ := hP.le _ hz
    refine (congrArg (p.app Δ) (hg Δ b hz)).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hs₀.1 Δ) b).trans ?_
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (partPoints.restrict_base ω β σ θ) Δ) b).symm
  case edge =>
    obtain ⟨b, rfl⟩ := hP.le _ hz
    rw [hg _ b hz]
    exact hs₀.2 b (Subsingleton.elim (α := Fin 1) _ _)

omit hO in
/-- A section on the parts at the start extends to the parts of level `0`, sending every edge to
a coCartesian one. -/
theorem exists_section_levelZero
    (g : ((levelsIn σ (LowerSet.Iic ({0} : Finset (Fin 2)))).preimage (pullback.fst _ ω) :
      (partPoints ω σ).Subcomplex).toSSet ⟶ E)
    (hgp : g ≫ p = Subfunctor.ι _ ≫ partPoints.base ω β σ)
    (hgM : ∀ e, IsCoCartesianEdge p (g.app (op ⦋1⦌) e)) :
    ∃ G : ((levelsIn σ (LowerSet.Iic ({0} : Finset (Fin 2)))).preimage (pullback.fst _ ω) ⊔
        (partsIn σ (lowParts 0)).preimage (pullback.fst _ ω) :
        (partPoints ω σ).Subcomplex).toSSet ⟶ E,
      G ≫ p = Subfunctor.ι _ ≫ partPoints.base ω β σ ∧
      (∀ e, IsCoCartesianEdge p (G.app (op ⦋1⦌) e)) ∧
      ∀ (Δ : SimplexCategoryᵒᵖ) (z : _) (h : z ∈ _), G.app Δ ⟨z, Or.inl h⟩ = g.app Δ ⟨z, h⟩ := by
  have hS : IsSplitBelow (0 : Fin 2) (LowerSet.Iic ({0} : Finset (Fin 2))) :=
    ⟨show Finset.Iic (0 : Fin 2) ⊆ {0} by decide,
      fun S hS => Finset.insert_subset (Finset.mem_singleton_self _) hS⟩
  obtain ⟨G, hG, hGp, hGM⟩ := (extendsFixing_lowParts ω β σ hW hp hpart hS
    (SSet.Subcomplex.isInitialBot.to E) bot_le).exists_extension_between g hgp fun e _ => hgM e
  refine ⟨G, hGp, fun e => hGM e ?_, fun Δ z h =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hG Δ) ⟨z, h⟩⟩
  have h0 : ∀ i, (partAt ω σ e.1 i).level = (0 : Fin 2) := fun i => by
    rcases e.2 with he | he
    · exact Finset.mem_singleton.1 (he (mem_levels.2 ⟨i, Or.inr (Or.inl rfl)⟩))
    · exact le_antisymm (he i) (Fin.zero_le _)
  exact (h0 0).trans (h0 1).symm

/-- **The section over an operator.** An object over the start of an operator extends to a
section over the operator that sends every edge to a coCartesian one. -/
theorem exists_coCartesian_section
    {s₀ : partPoints ω (σ.whiskerLeft (SimplexCategory.δ (1 : Fin 2)).toOrderHom.monotone.functor) ⟶
      E}
    (hs₀ : IsCorrespondenceSection ω β p _ s₀) :
    ∃ F : partPoints ω σ ⟶ E, F ≫ p = partPoints.base ω β σ ∧
      (∀ e, IsCoCartesianEdge p (F.app (op ⦋1⦌) e)) ∧
      partPoints.restrict ω σ (SimplexCategory.δ 1).toOrderHom ≫ F = s₀ := by
  have := quasicategory_tensor_NFin B
  obtain ⟨g, hgp, hgM, hg⟩ := exists_section_start σ hs₀
  obtain ⟨G, hGp, hGM, hGg⟩ := exists_section_levelZero hW hp hpart σ g hgp hgM
  obtain ⟨F, hFQ, hFp, hFM⟩ := (extendsFixing_of_lower (σ := σ) (g := ⟨fun _ => 0, monotone_const⟩)
    (fun l => Fin.zero_le l) hp hO (R := fun _ _ => True) (fun _ => trivial) (fun _ _ _ => trivial)
    (A := levelsIn σ (LowerSet.Iic ({0} : Finset (Fin 2))) ⊔ partsIn σ (lowParts 0))
    (fun Δ z => Or.inr fun _ => (show (0 : Fin 2) ≤ 0 from le_rfl))
    (fun Δ z t hz => Or.inr fun i => by
      rw [obj_nerveHomotopy_lower]
      split_ifs
      · exact (show (0 : Fin 2) ≤ 0 from le_rfl)
      · rcases hz with hz | hz
        · exact (Finset.mem_singleton.1 (hz (mem_levels.2 ⟨i, Or.inr (Or.inl rfl)⟩))).le
        · exact hz i)
    (d := SSet.Subcomplex.isInitialBot.to E) bot_le).exists_extension G hGp fun e _ => hGM e
  refine ⟨F, hFp, fun e => hFM e trivial, ?_⟩
  ext Δ b
  obtain ⟨hb, hb'⟩ := hg Δ b
  exact ((ConcreteCategory.congr_hom (NatTrans.congr_app hFQ Δ) ⟨_, Or.inl hb⟩).trans
    (hGg Δ _ hb)).trans hb'

/-- **Families on correspondences over spaces that depend only on the output are coCartesian
fibrations.** -/
theorem isCoCartesianFibration_proj_of_liftsAlongOutputs :
    IsCoCartesianFibration (correspondenceFamily.proj ω β p) := by
  have := quasicategory_tensor_NFin B
  refine ⟨innerFibration_proj_of_leftFibration ω β hW hp hpart, fun x f hf => ?_⟩
  obtain ⟨σ₀, s₀, hs₀⟩ := x
  obtain rfl : f.whiskerLeft (SimplexCategory.δ (1 : Fin 2)).toOrderHom.monotone.functor = σ₀ := hf
  obtain ⟨F, hFp, hFM, hF₀⟩ := exists_coCartesian_section hW hO hp hpart f hs₀
  let e : (correspondenceFamily ω β p) _⦋1⦌ := ⟨f, F, hFp, fun x _ => hFM x⟩
  exact ⟨e, congrArg (Sigma.mk _) (Subtype.ext hF₀), rfl,
    isCoCartesianEdge_of_extends hp (extendsFromSpines_of_leftFibration hW hp hpart)
      (extendsFromEdge_of_coCartesian hW hO hp hpart (e := e) hFM)⟩

end LanglandsSpectral
