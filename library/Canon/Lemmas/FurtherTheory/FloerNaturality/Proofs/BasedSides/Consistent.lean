/-
Isomorphisms between sides which respect the comparison with a generic one.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Anchors

/-!
# Consistent isomorphisms

An isomorphism between the values at two sides is consistent when it respects the comparison of
these sides with every side in general position to finitely many others. Composites and inverses of
consistent isomorphisms are consistent, and so is a step off the spines and the anchor of an
anchored function.

## Main definitions and results

* `FurtherTheory.FloerNaturality.SideFunctor.IsConsistent`: consistent isomorphisms;
* `FurtherTheory.FloerNaturality.SideFunctor.IsConsistent.of_isOpen`: steps off the spines;
* `FurtherTheory.FloerNaturality.SideFunctor.IsConsistent.eq_refl`: with a generic side for all
  finite sets of anchored functions, consistent loops are trivial.
-/

noncomputable section

open CategoryTheory Set Filter Function FloerAnalysis
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherTheory.FloerNaturality

open Canon HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The cores of the first function meet the spines of the second one and the anchor only where the
functions and the fields agree. -/
def IsClear {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] (E : Set M)
    (f₀ : M → ℝ) (Z₀ : M → E3) (a₀ b₀ : M → ℝ) (p : (M → ℝ) × (M → E3)) : Prop :=
  ∀ φ, IsFlowOf φ p.2 → ∀ x ∈ cores a₀ b₀, x ∈ spines φ p.1 ∪ E →
    f₀ =ᶠ[𝓝 x] p.1 ∧ Z₀ =ᶠ[𝓝 x] p.2

namespace SideFunctor

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {g : X.carrier → ℝ} {Z : X.carrier → E3} {E : Set X.carrier} {m m' : X.carrier}
  {f₀ a₀ b₀ a b a' b' : X.carrier → ℝ} {Z₀ : X.carrier → E3}
  {p p' p'' : (X.carrier → ℝ) × (X.carrier → E3)} {Y U U' U'' : BasedSide X}

/-- The side of an anchored function. -/
def IsSideOf (g : X.carrier → ℝ) (Z : X.carrier → E3) (E : Set X.carrier)
    (p : (X.carrier → ℝ) × (X.carrier → E3)) (U : BasedSide X) : Prop :=
  IsAnchored g Z E p.1 p.2 ∧ U.carrier = {x | p.1 x < 0}

variable (S) in
/-- The isomorphism respects the comparison with every side which is in general position to a
certain finite set of anchored functions. -/
def IsConsistent (g : X.carrier → ℝ) (Z : X.carrier → E3) (E : Set X.carrier)
    (p p' : (X.carrier → ℝ) × (X.carrier → E3)) (φ : S.obj U ≅ S.obj U') : Prop :=
  ∃ D : Set ((X.carrier → ℝ) × (X.carrier → E3)), D.Finite ∧ (∀ q ∈ D, IsAnchored g Z E q.1 q.2) ∧
    ∀ ⦃Y : BasedSide X⦄ ⦃f₀ a₀ b₀ : X.carrier → ℝ⦄ ⦃Z₀ : X.carrier → E3⦄,
      IsCored f₀ Z₀ a₀ b₀ X.basepoint → Y.carrier = {x | f₀ x < 0} →
      (∀ q ∈ D, IsClear E f₀ Z₀ a₀ b₀ q) → ∀ ⦃a b a' b' : X.carrier → ℝ⦄,
      IsCored p.1 p.2 a b X.basepoint → IsCored p'.1 p'.2 a' b' X.basepoint →
      (∀ x ∈ cores a₀ b₀, x ∈ cores a b → f₀ =ᶠ[𝓝 x] p.1 ∧ Z₀ =ᶠ[𝓝 x] p.2) →
      (∀ x ∈ cores a₀ b₀, x ∈ cores a' b' → f₀ =ᶠ[𝓝 x] p'.1 ∧ Z₀ =ᶠ[𝓝 x] p'.2) →
      ∀ (c : S.obj Y ≅ S.obj U) (c' : S.obj Y ≅ S.obj U'), S.IsPotential f₀ a₀ b₀ p.1 a b c →
      S.IsPotential f₀ a₀ b₀ p'.1 a' b' c' → c ≪≫ φ = c'

/-- Comparisons depend only on the side. -/
theorem IsPotential.unique (hS : S.IsSimpleOffParallels) (h₀ : IsCored f₀ Z₀ a₀ b₀ X.basepoint)
    (h : IsCored p.1 p.2 a b X.basepoint) (h' : IsCored p'.1 p'.2 a' b' X.basepoint)
    (hY : Y.carrier = {x | f₀ x < 0}) (hU : U.carrier = {x | p.1 x < 0})
    (hU' : U.carrier = {x | p'.1 x < 0})
    (hpos : ∀ x ∈ cores a₀ b₀, x ∈ cores a b → f₀ =ᶠ[𝓝 x] p.1 ∧ Z₀ =ᶠ[𝓝 x] p.2)
    (hpos' : ∀ x ∈ cores a₀ b₀, x ∈ cores a' b' → f₀ =ᶠ[𝓝 x] p'.1 ∧ Z₀ =ᶠ[𝓝 x] p'.2)
    {c c' : S.obj Y ≅ S.obj U} (hc : S.IsPotential f₀ a₀ b₀ p.1 a b c)
    (hc' : S.IsPotential f₀ a₀ b₀ p'.1 a' b' c') : c = c' := by
  have := hc.trans_eq hS h₀ h h' hY hU hU' hpos hpos' (φ := Iso.refl _)
    (.refl U (IsSideOfGerm.isBelow (hU ▸ h.isSideOfGerm fun _ _ => .rfl) subset_rfl
      fun _ _ => .rfl))
    h.ordered (fun x => Set.ext_iff.1 (hU.symm.trans hU') x) (fun _ _ => .rfl) hc'
  rwa [Iso.trans_refl] at this

/-- Thin cores of an anchored function are in general position to clear cores. -/
theorem exists_thin (hE : IsAnchor g Z E X.basepoint m m') (hp : IsAnchored g Z E p.1 p.2)
    (h₀ : IsCored f₀ Z₀ a₀ b₀ X.basepoint) (hclear : IsClear E f₀ Z₀ a₀ b₀ p)
    {φ : ℝ → X.carrier → X.carrier} (hφ : IsFlowOf φ p.2) {N : Set X.carrier} (hN : IsOpen N)
    (hsN : spines φ p.1 ⊆ N) (hEN : E ⊆ N) :
    ∃ a b, IsCored p.1 p.2 a b X.basepoint ∧ cores a b ⊆ N ∧
      ∀ x ∈ cores a₀ b₀, x ∈ cores a b → f₀ =ᶠ[𝓝 x] p.1 ∧ Z₀ =ᶠ[𝓝 x] p.2 := by
  set G : Set X.carrier := {x | ∀ᶠ y in 𝓝 x, f₀ y = p.1 y ∧ Z₀ y = p.2 y}
  have hG : IsOpen G := isOpen_setOfPred_eventually_nhds
  have hin : ∀ x ∈ spines φ p.1 ∪ E, x ∉ cores a₀ b₀ \ G := fun x hx hx' =>
    hx'.2 ((hclear φ hφ x hx'.1 hx).1.and (hclear φ hφ x hx'.1 hx).2)
  obtain ⟨a, b, hab, hO⟩ := hp.exists_isCored hE hφ
    (hN.inter (h₀.isClosed_cores.sdiff hG).isOpen_compl) (fun x hx => ⟨hsN hx, hin x (.inl hx)⟩)
    fun x hx => ⟨hEN hx, hin x (.inr hx)⟩
  refine ⟨a, b, hab, fun x hx => (hO hx).1, fun x hx₀ hx => ?_⟩
  have hxG : x ∈ G := by_contra fun h => (hO hx).2 ⟨hx₀, h⟩
  exact ⟨hxG.mono fun y hy => hy.1, hxG.mono fun y hy => hy.2⟩

namespace IsConsistent

/-- The identity is consistent, between any two anchored functions with one side. -/
theorem refl (hS : S.IsSimpleOffParallels) (hp : IsSideOf g Z E p U) (hp' : IsSideOf g Z E p' U) :
    S.IsConsistent g Z E p p' (Iso.refl (S.obj U)) :=
  ⟨∅, finite_empty, fun q hq => absurd hq (notMem_empty q),
    fun _ _ _ _ _ h₀ hY _ _ _ _ _ h h' hpos hpos' c c' hc hc' => by
      rw [Iso.trans_refl]
      exact hc.unique hS h₀ h h' hY hp.2 hp'.2 hpos hpos' hc'⟩

/-- The inverse of a consistent isomorphism is consistent. -/
theorem symm {φ : S.obj U ≅ S.obj U'} (h : S.IsConsistent g Z E p p' φ) :
    S.IsConsistent g Z E p' p φ.symm := by
  obtain ⟨D, hD, hDa, h⟩ := h
  refine ⟨D, hD, hDa, fun _ _ _ _ _ h₀ hY hcl _ _ _ _ hp' hp hpos' hpos c' c hc' hc => ?_⟩
  rw [← h h₀ hY hcl hp hp' hpos hpos' c c' hc hc', Iso.trans_assoc, Iso.self_symm_id,
    Iso.trans_refl]

/-- The composite of consistent isomorphisms is consistent. -/
theorem trans (hE : IsAnchor g Z E X.basepoint m m') (hp' : IsSideOf g Z E p' U')
    {φ : S.obj U ≅ S.obj U'} {φ' : S.obj U' ≅ S.obj U''} (h : S.IsConsistent g Z E p p' φ)
    (h' : S.IsConsistent g Z E p' p'' φ') : S.IsConsistent g Z E p p'' (φ ≪≫ φ') := by
  obtain ⟨D, hD, hDa, h⟩ := h
  obtain ⟨D', hD', hDa', h'⟩ := h'
  refine ⟨insert p' (D ∪ D'), (hD.union hD').insert p', fun q hq => ?_,
    fun _ _ _ _ _ h₀ hY hcl _ _ _ _ h1 h3 hpos1 hpos3 c c'' hc hc'' => ?_⟩
  · rcases hq with rfl | hq | hq
    exacts [hp'.1, hDa q hq, hDa' q hq]
  · obtain ⟨ψ, hψ⟩ := exists_isFlowOf hp'.1.ordered.splitting.pseudoGradient.contMDiff_field
    obtain ⟨a, b, h2, -, hpos2⟩ := exists_thin hE hp'.1 h₀ (hcl p' (mem_insert _ _)) hψ isOpen_univ
      (subset_univ _) (subset_univ _)
    obtain ⟨c', hc'⟩ := exists_isPotential (S := S) h₀ h2 hY hp'.2 hpos2
    rw [← Iso.trans_assoc,
      h h₀ hY (fun q hq => hcl q (.inr (.inl hq))) h1 h2 hpos1 hpos2 c c' hc hc',
      h' h₀ hY (fun q hq => hcl q (.inr (.inr hq))) h2 h3 hpos2 hpos3 c' c'' hc' hc'']

/-- **Steps off the spines and the anchor are consistent** when the new side is that of an ordered
function which is the old one there. -/
theorem of_isOpen (hS : S.IsSimpleOffParallels) (hE : IsAnchor g Z E X.basepoint m m')
    (hp : IsSideOf g Z E p U) (hp' : IsSideOf g Z E p' U') {ψ : ℝ → X.carrier → X.carrier}
    (hψ : IsFlowOf ψ p.2) {N : Set X.carrier} (hN : IsOpen N) (hsN : spines ψ p.1 ⊆ N) (hEN : E ⊆ N)
    {φ : S.obj U ≅ S.obj U'} (hφ : ∀ B ⊆ N, U.IsBelow p.1 B → U'.IsBelow p.1 B →
      S.IsCompositeOff (BasedSide.IsBelow p.1 B) B φ)
    {f₂ : X.carrier → ℝ} {Z₂ : X.carrier → E3} (h₂ : IsOrdered f₂ Z₂)
    (hf₂ : U'.carrier = {x | f₂ x < 0}) (hf₂N : EqOn f₂ p.1 N) : S.IsConsistent g Z E p p' φ := by
  refine ⟨{p}, finite_singleton p, fun q hq => hq ▸ hp.1,
    fun _ _ _ _ _ h₀ hY hcl _ _ _ _ h h' hpos hpos' c c' hc hc' => ?_⟩
  obtain ⟨a, b, h1, hab, hpos1⟩ := exists_thin hE hp.1 h₀ (hcl p rfl) hψ hN hsN hEN
  obtain ⟨c₁, hc₁⟩ := exists_isPotential (S := S) h₀ h1 hY hp.2 hpos1
  rw [hc.unique hS h₀ h h1 hY hp.2 hp.2 hpos hpos1 hc₁]
  have hBN : {x | 0 ≤ b x} ⊆ N := subset_union_right.trans hab
  have hev : ∀ x ∈ N, f₂ =ᶠ[𝓝 x] p.1 := fun x hx => hf₂N.eventuallyEq_of_mem (hN.mem_nhds hx)
  refine hc₁.trans_eq hS h₀ h1 h' hY hp.2 hp'.2 hpos1 hpos' (hφ _ hBN
    (IsSideOfGerm.isBelow (hp.2 ▸ h1.isSideOfGerm fun _ _ => .rfl) subset_rfl fun _ _ => .rfl)
    ⟨f₂, h₂.morse, fun x hx => hev x (hBN hx), hf₂ ▸ ⟨_, f₂, h₂.splitting, rfl⟩,
      fun x hx hxw hc => ?_⟩) h₂ (fun x => Set.ext_iff.1 (hf₂.symm.trans hp'.2) x)
    (fun x hx => hev x (hBN hx)) hc'
  have h3 : f₂ x ≤ 0 := closure_minimal (fun y hy => (hf₂.subset hy).le)
    (isClosed_le h₂.morse.1.continuous continuous_const) hc
  rw [(hev x (hBN hx)).eq_of_nhds] at h3
  exact h3.not_gt (h1.pos_of_high x hx hxw)

/-- **Consistent loops are trivial** when there is a generic side to every finite set. -/
theorem eq_refl (hE : IsAnchor g Z E X.basepoint m m') (hp : IsSideOf g Z E p U)
    (hgen : ∀ D : Set ((X.carrier → ℝ) × (X.carrier → E3)), D.Finite → D.Nonempty →
      (∀ q ∈ D, IsAnchored g Z E q.1 q.2) → ∃ f₀ Z₀, IsAnchored g Z E f₀ Z₀ ∧
        ∀ q ∈ D, ∀ φ ψ, IsFlowOf φ Z₀ → IsFlowOf ψ q.2 → ∀ x ∈ spines φ f₀, x ∈ spines ψ q.1 →
          f₀ =ᶠ[𝓝 x] q.1 ∧ Z₀ =ᶠ[𝓝 x] q.2)
    {φ : S.obj U ≅ S.obj U} (h : S.IsConsistent g Z E p p φ) : φ = Iso.refl _ := by
  obtain ⟨D, hD, hDa, h⟩ := h
  have hDa' : ∀ q ∈ insert p D, IsAnchored g Z E q.1 q.2 := fun q hq =>
    hq.elim (fun hq => hq ▸ hp.1) (hDa q)
  obtain ⟨f₀, Z₀, hf₀, hgen⟩ := hgen (insert p D) (hD.insert p) (insert_nonempty p D) hDa'
  obtain ⟨φ₀, hφ₀⟩ := exists_isFlowOf hf₀.ordered.splitting.pseudoGradient.contMDiff_field
  have hfield : ∀ q ∈ insert p D, ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, q.2 x⟩ : TangentBundle (𝓡 3) X.carrier) := fun q hq =>
    (hDa' q hq).ordered.splitting.pseudoGradient.contMDiff_field
  choose! ψ hψ using fun q (hq : q ∈ insert p D) => exists_isFlowOf (hfield q hq)
  -- the spines of the others off the points where the functions agree
  set K : (X.carrier → ℝ) × (X.carrier → E3) → Set X.carrier := fun q =>
    (spines (ψ q) q.1 ∪ E) \ {x | ∀ᶠ y in 𝓝 x, f₀ y = q.1 y ∧ Z₀ y = q.2 y}
  have hK : IsClosed (⋃ q ∈ insert p D, K q) := (hD.insert p).isClosed_biUnion fun q hq =>
    ((isOpen_iff_mem_nhds.2 fun x hx => ((hDa' q hq).ordered.splitting.cut.contMDiffAt_crossTime
      (hψ q hq) hx).1).isClosed_compl.union hE.isClosed).sdiff isOpen_setOfPred_eventually_nhds
  obtain ⟨a₀, b₀, h₀, hO⟩ := hf₀.exists_isCored hE hφ₀ hK.isOpen_compl
    (fun x hx hxK => by
      obtain ⟨q, hq, hx', hxG⟩ := mem_iUnion₂.1 hxK
      rcases hx' with hx' | hx'
      · have := hgen q hq φ₀ (ψ q) hφ₀ (hψ q hq) x hx hx'
        exact hxG (this.1.and this.2)
      · exact hxG (((hf₀.eq x hx').1.trans ((hDa' q hq).eq x hx').1.symm).and
          ((hf₀.eq x hx').2.trans ((hDa' q hq).eq x hx').2.symm)))
    fun x hx hxK => by
      obtain ⟨q, hq, -, hxG⟩ := mem_iUnion₂.1 hxK
      exact hxG (((hf₀.eq x hx).1.trans ((hDa' q hq).eq x hx).1.symm).and
        ((hf₀.eq x hx).2.trans ((hDa' q hq).eq x hx).2.symm))
  have hclear : ∀ q ∈ insert p D, IsClear E f₀ Z₀ a₀ b₀ q := fun q hq χ hχ x hx hxs => by
    have hχψ : χ = ψ q := funext fun t => funext fun x =>
      (hψ q hq).eq_of_forall_eq hχ (hfield q hq) (fun _ => rfl) t
    have hxG := by_contra fun h => hO hx (mem_iUnion₂.2 ⟨q, hq, hχψ ▸ hxs, h⟩)
    exact ⟨hxG.mono fun y hy => hy.1, hxG.mono fun y hy => hy.2⟩
  obtain ⟨Y, hY⟩ := (h₀.isSideOfGerm fun _ _ => .rfl).exists_basedSide
    (h₀.isLowCore.isFrame h₀.isHighCore h₀.contMDiff_field)
  obtain ⟨a, b, h1, -, hpos⟩ := exists_thin hE hp.1 h₀ (hclear p (mem_insert p D))
    (hψ p (mem_insert p D)) isOpen_univ (subset_univ _) (subset_univ _)
  obtain ⟨c, hc⟩ := exists_isPotential (S := S) h₀ h1 hY hp.2 hpos
  have e := h h₀ hY (fun q hq => hclear q (.inr hq)) h1 h1 hpos hpos c c hc hc
  have e' := congrArg (fun ψ => c.symm ≪≫ ψ) e
  simpa only [← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans] using e'

end IsConsistent

end SideFunctor

end FurtherTheory.FloerNaturality

end
