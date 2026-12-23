/-
Data on the cobordisms of foams which are good if they are regular over the orbifolds.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.ChangedLimits
import Canon.Lemmas.FurtherProofs.FoamMaps.Joined
import Canon.Lemmas.FurtherProofs.Webs.CarriedInstantons
import Canon.Lemmas.FurtherProofs.Webs.InstantonSolutions

/-!
# Good data on the cobordisms of foams

All instantons on a cobordism are isomorphic to some whose limits lie on one of finitely many marked
bundles at each end.  So the data are good if for these bundles at the ends the solutions over the
orbifold are regular, on all marked bundles over the cobordism.

## Main results

* `InstantonWeb.CylinderCobordism.exists_hasLimits_withForm`: finitely many limits.
* `InstantonWeb.CylinderCobordism.isGoodUpTo_of_isRegularTo`: good data.
-/

open scoped Manifold ContDiff
open Set GaugeAnalysis.BifoldConnection FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FarTopology.Excision.FrameHolonomy (isBundleIso_star)
open GaugeAnalysis.Marking (carries_carriedForm isConnection_carriedForm)

noncomputable section

namespace InstantonWeb

/-- Connections on isomorphic marked bundles are isomorphic to connections on one of them. -/
private theorem exists_isIso_withForm {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S} {α β : MarkedConnection A U w}
    (h : α.SameBundle β) : ∃ B σ, β.IsIso (α.withForm B) σ :=
  let ⟨_, hτ, hs⟩ := h
  ⟨⟨_, isConnection_carriedForm (isBundleIso_star hτ) β.isConnection⟩, _, isBundleIso_star hτ,
    carries_carriedForm (isBundleIso_star hτ), isCompatible_symm hτ hs⟩

namespace CylinderCobordism

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] {S U w S' U' w' : Set M}
  {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'} {S₄ U₄ w₄ : Set (ℝ × M)}
  (X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄)
  (ha : ∀ i, Convex ℝ (a.atlas.domain i)) (hb : ∀ i, Convex ℝ (b.atlas.domain i))

local instance : BorelSpace M := ⟨rfl⟩

include ha hb in
/-- If a connection tends to connections on the bundles of `α` and `β`, then another connection on
its bundle is equal to `α` and `β` far out. -/
private theorem exists_isAsymptotic (hX : ∀ i, Convex ℝ (X.atlas.domain i))
    {c : MarkedConnection X.atlas U₄ w₄} {α : MarkedConnection a.atlas U w}
    {β : MarkedConnection b.atlas U' w'} {α₁ : {A // α.bundle.IsConnection A}}
    {β₁ : {A // β.bundle.IsConnection A}} (h : X.HasLimits (c, α.withForm α₁, β.withForm β₁)) :
    ∃ C, X.left.IsAsymptotic (c.withForm C) α (Iic (-1)) ∧
      X.right.IsAsymptotic (c.withForm C) β (Ici 2) := by
  have h1 := BifoldEnds.Model.exists_slicePart_eq (D := X.bifoldEnds ha hb h.2.2.1 h.2.2.2)
    (ho := X.isOriented) (hA := hX) c.isConnection (α := X.endForm ha hb _ _ α.form β.form)
    (fun | .inl _ => α.isConnection | .inr _ => β.isConnection) (half_pos one_pos)
  obtain ⟨C, hC, h1⟩ := h1
  have h2 := (BifoldEnds.Model.tendsTo_iff (B := C) h1 (half_lt_self one_pos)).2 fun e => by
    rw [sub_self]
    show IsExpSmall _ fun _ => 0
    exact ⟨1, one_pos, fun i C _ _ k => ⟨0, fun t _ x _ => ⟨by simp, fun μ => by simp⟩⟩⟩
  have h3 := (X.forall_isExpSmall_iff ha hb).1 h2
  exact ⟨⟨C, hC⟩, ⟨h.2.2.1.1, h.2.2.1.2.1, h.2.2.1.2.2.1, h3.1⟩, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h3.2⟩

include ha hb in
/-- **Connections with limits** on the marked bundles of `α` and `β` live on marked bundles with the
limits `α` and `β`. -/
theorem exists_hasLimits_withForm (hX : ∀ i, Convex ℝ (X.atlas.domain i)) {I : X.Triple}
    (hI : X.HasLimits I) {α : MarkedConnection a.atlas U w} {β : MarkedConnection b.atlas U' w'}
    (hα : α.IsReduced) (hβ : β.IsReduced) (hαI : α.SameBundle I.2.1) (hβI : β.SameBundle I.2.2) :
    ∃ (c : MarkedConnection X.atlas U₄ w₄) (C : {C // c.bundle.IsConnection C})
      (α₁ : {A // α.bundle.IsConnection A}) (β₁ : {A // β.bundle.IsConnection A}) (τ : _),
      X.left.IsAsymptotic c α (Iic (-1)) ∧ X.right.IsAsymptotic c β (Ici 2) ∧
        I.1.IsIso (c.withForm C) τ ∧ X.HasLimits (c.withForm C, α.withForm α₁, β.withForm β₁) := by
  obtain ⟨α₁, σ, hσ⟩ := exists_isIso_withForm hαI
  obtain ⟨β₁, σ', hσ'⟩ := exists_isIso_withForm hβI
  obtain ⟨c₀, τ₀, hc₀, hl₀⟩ := X.exists_isIso_left hI hσ ⟨hα.1, hα.2⟩
  obtain ⟨c, τ, hc, hl⟩ := X.exists_isIso_right hl₀ hσ' ⟨hβ.1, hβ.2⟩
  obtain ⟨C, hCα, hCβ⟩ := X.exists_isAsymptotic ha hb hX hl
  exact ⟨c.withForm C, ⟨c.form, c.isConnection⟩, α₁, β₁, _, hCα, hCβ, isIso_trans hc₀ hc, hl⟩

/-- **Good data**: the solutions over the orbifolds are regular on all bundles with ends in `s` and
`s'`. -/
theorem isGoodUpTo_of_isRegularTo (hX : ∀ i, Convex ℝ (X.atlas.domain i)) {k : ℤ}
    {s : Set (MarkedConnection a.atlas U w)} {s' : Set (MarkedConnection b.atlas U' w')}
    (hs : ∀ α ∈ s, α.IsReduced) (hs' : ∀ β ∈ s', β.IsReduced)
    (hsa : ∀ c : a.CriticalPoint, ∃ α ∈ s, α.SameBundle c.1)
    (hsb : ∀ c : b.CriticalPoint, ∃ β ∈ s', β.SameBundle c.1)
    {T : ∀ α, SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
    {T' : ∀ β, SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions}
    (hT : ∀ α, IsTermOf a.metric a.isOriented ha a.perturbation α.spin α.isConnection (T α))
    (hT' : ∀ β, IsTermOf b.metric b.isOriented hb b.perturbation β.spin β.isConnection (T' β))
    (hTr : ∀ α, (T α).IsRegular) (hTr' : ∀ β, (T' β).IsRegular) {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ s ≤ δ, X.leftEnd.cutoff s = 0 ∧ X.leftEnd.bump s = 0 ∧
      X.rightEnd.cutoff s = 0 ∧ X.rightEnd.bump s = 0)
    (h : ∀ α ∈ s, ∀ β ∈ s', ∀ {c : MarkedConnection X.atlas U₄ w₄}
      (hα : X.left.IsAsymptotic c α (Iic (-1))) (hβ : X.right.IsAsymptotic c β (Ici 2)),
        ∃ (m : (X.bifoldEnds ha hb hα hβ).Model X.isOriented hX (X.sliceTerm ha hb (T α) (T' β)) δ)
          (Q : Family m.bundle Unit), Q.metric () = 1 ∧
            m.IsTermOf (Q.term ()) (X.endTerm ha hb α β) ∧
              ∀ x, (Q.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ m.ends.withLimits x} k) :
    X.IsGoodUpTo k := by
  intro I hI d hd hdi
  obtain ⟨α, hα, hαI⟩ := hsa ⟨I.2.1, hI.1⟩
  obtain ⟨β, hβ, hβI⟩ := hsb ⟨I.2.2, hI.2.1⟩
  obtain ⟨c, C, α₁, β₁, τ, hCα, hCβ, hτ, hl⟩ := X.exists_hasLimits_withForm ha hb hX hdi.1 (hs α hα)
    (hs' β hβ) hαI hβI
  have h1 := X.isInstanton_of_isIso hdi.1 hl hτ
  obtain ⟨m, Q, hQ1, hQt, hQ⟩ := h α hα β hβ hCα hCβ
  have h2 := (X.isSolution_read_iff ha hb hX hCα hCβ (hT α) (hT' β) hδ h0 m hl hQ1 hQt).2 (h1.1 hI)
  obtain ⟨-, Y, -, h3⟩ := X.exists_read_mem_withLimits ha hb hX hCα hCβ (hT α) (hT' β) m hl
  have h4 := (X.hasIndex_withForm_iff ha hb hX hCα hCβ (hT α) (hT' β) (hTr α) (hTr' β) hδ h0 m hQ1
    hQt hl).1 (h1.2.2 d hdi)
  obtain ⟨L, hL, hF, rfl⟩ := h4
  have h5 := (X.isRegular_withForm_iff ha hb hX hCα hCβ (hT α) (hT' β) (hTr α) (hTr' β) hδ h0 m hQ1
    hQt hl hL).2 (hQ _ _ ⟨h2, h3⟩ L hL hF hd)
  exact (X.isInstanton_of_isIso hl hdi.1 (isIso_symm hτ)).2.1 h5

end CylinderCobordism

end InstantonWeb
