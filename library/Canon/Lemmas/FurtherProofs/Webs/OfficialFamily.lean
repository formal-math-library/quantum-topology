/-
The equation of instantons on a cobordism of foams as a family over the orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PerturbationTerm
import Canon.Lemmas.FurtherProofs.Webs.CobordismEnds

/-!
# The official equation on a cobordism of foams

The instantons on a cobordism of foams solve equations over the orbifold, one for each marked
bundle.  They are perturbed on the ends only, over the solid tori of the perturbations.

## Main results

* `InstantonWeb.CylinderCobordism.exists_familyOver`: these equations.
* `InstantonWeb.CylinderCobordism.exists_family`: they are perturbed on the ends only.
-/

open scoped Manifold ContDiff
open Set FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.InstantonKnot (AllAvoid)

noncomputable section

namespace InstantonWeb.CylinderCobordism

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] {S U w S' U' w' : Set M}
  {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'} {S₄ U₄ w₄ : Set (ℝ × M)}
  (X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄)
  {ha : ∀ i, Convex ℝ (a.atlas.domain i)} {hb : ∀ i, Convex ℝ (b.atlas.domain i)}
  {α : MarkedConnection a.atlas U w} {β : MarkedConnection b.atlas U' w'}
  {c : MarkedConnection X.atlas U₄ w₄}

local instance : BorelSpace M := ⟨rfl⟩

variable (ha hb α β) in
/-- The gradients of perturbations at the two ends. -/
private def gradients (π : Perturbation a.atlas U w) (π' : Perturbation b.atlas U' w') :
    ∀ e, FrameOneForm (X.slices ha hb α β e).atlas → FrameOneForm (X.slices ha hb α β e).atlas
  | .inl _ => π.gradient a.metric α.spin
  | .inr _ => π'.gradient b.metric β.spin

private theorem isTermOf_gradients {π : Perturbation a.atlas U w} {π' : Perturbation b.atlas U' w'}
    {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
    {T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions}
    (hT : IsTermOf a.metric a.isOriented ha π α.spin α.isConnection T)
    (hT' : IsTermOf b.metric b.isOriented hb π' β.spin β.isConnection T') :
    ∀ e, (X.slices ha hb α β e).IsTermOf (X.sliceTerm ha hb T T' e) (X.gradients ha hb α β π π' e)
  | .inl _ => hT
  | .inr _ => hT'

variable (hα : X.left.IsAsymptotic c α (Iic (-1)))
  (hβ : X.right.IsAsymptotic c β (Ici 2)) {hX : ∀ i, Convex ℝ (X.atlas.domain i)}
  {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
  {T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions}
  (hT : IsTermOf a.metric a.isOriented ha a.perturbation α.spin α.isConnection T)
  (hT' : IsTermOf b.metric b.isOriented hb b.perturbation β.spin β.isConnection T')
  {δ r : ℝ} (hδ : 0 ≤ δ) (hr : 0 < r)
  (h0 : ∀ s ≤ δ + r, X.leftEnd.cutoff s = 0 ∧ X.leftEnd.bump s = 0 ∧
    X.rightEnd.cutoff s = 0 ∧ X.rightEnd.bump s = 0)
  (m : (X.bifoldEnds ha hb hα hβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ)
include hT hT' hδ hr h0

/-- **The equation of instantons** on a cobordism of foams is an equation over the orbifold.  It is
perturbed on the ends only, over sets which contain the solid tori of the perturbations. -/
theorem exists_familyOver {Z : ∀ e, Set (X.slices ha hb α β e).Slice} (hZ : ∀ e, IsClosed (Z e))
    (hTZ : ∀ e, DependsOn (X.sliceTerm ha hb T T' e).majorant.toFun (Z e))
    (hlZ : AllAvoid X.leftEnd.auxiliary (Z (.inl 0))ᶜ)
    (hrZ : AllAvoid X.rightEnd.auxiliary (Z (.inr 0))ᶜ) :
    ∃ Q : Family m.bundle Unit, Q.metric () = 1 ∧ Q.IsCylindrical m.ends ∧
      Q.IsSlicedAfter m.ends 0 r ∧ m.IsTermOf (Q.term ()) (X.endTerm ha hb α β) ∧
        ∀ D, m.ends.region r Z ⊆ D → Q.IsWithin D := by
  obtain ⟨R, ⟨-, hRZ⟩, hR⟩ := Official.exists_isSmoothTerm a.metric a.isOriented ha
    X.leftEnd.auxiliary α.spin α.isConnection
  obtain ⟨R', ⟨-, hRZ'⟩, hR'⟩ := Official.exists_isSmoothTerm b.metric b.isOriented hb
    X.rightEnd.auxiliary β.spin β.isConnection
  have hM : ∀ e, PreconnectedSpace (X.slices ha hb α β e).Space
    | .inl _ => inferInstanceAs (PreconnectedSpace M)
    | .inr _ => inferInstanceAs (PreconnectedSpace M)
  have h1 : ∀ e, DependsOn (X.sliceTerm ha hb R R' e).majorant.toFun (Z e)
    | .inl 0 => compl_compl (Z (.inl 0)) ▸ hRZ _ hlZ
    | .inr 0 => compl_compl (Z (.inr 0)) ▸ hRZ' _ hrZ
  -- the weights of the perturbations
  let φ (f g : ℝ → ℝ) : Fin 1 ⊕ Fin 1 → ℝ → ℝ :=
    Sum.elim (fun _ t => f (-t)) fun _ t => g (t - 1)
  have hφ {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (e) : ContDiff ℝ ∞ (φ f g e) :=
    e.rec (fun _ => hf.comp contDiff_neg) fun _ => hg.comp (contDiff_id.sub contDiff_const)
  obtain ⟨_, -, hl⟩ := X.collar_leftEnd
  obtain ⟨_, -, hr'⟩ := X.collar_rightEnd
  obtain ⟨Q, hQ1, hQ, hQs, hQt, -, hQC⟩ := m.exists_family (r := r) (r' := X.reach - δ)
    hδ (X.isTermOf_gradients hT hT') (X.isTermOf_gradients hR hR') hZ hTZ h1
    (hφ X.leftEnd.contDiff.1 X.rightEnd.contDiff.1)
    (hφ X.leftEnd.contDiff.2 X.rightEnd.contDiff.2) hr
    (Sum.rec (fun _ t (ht : -1 * t ≤ 0 + δ + r) => by
      obtain ⟨h1, h2, -⟩ := h0 (-t) (by linarith)
      exact ⟨h1, h2⟩) fun _ t (ht : 1 * t ≤ 1 + δ + r) => (h0 (t - 1) (by linarith)).2.2)
    (Sum.rec (fun _ t (ht : 0 + δ + (X.reach - δ) ≤ -1 * t) => (hl (-t)).2 (by linarith))
      fun _ t (ht : 1 + δ + (X.reach - δ) ≤ 1 * t) => (hr' (t - 1)).2 (by linarith))
  refine ⟨Q, hQ1, hQ, hQs, ?_, hQC⟩
  convert hQt using 1
  funext e
  rcases e with i | i <;> rfl

/-- **The equation of instantons** on a cobordism of foams is an equation over the orbifold, which
is perturbed on the ends only. -/
theorem exists_family :
    ∃ Q : Family m.bundle Unit, Q.metric () = 1 ∧ Q.IsCylindrical m.ends ∧
      Q.IsSlicedAfter m.ends 0 r ∧ m.IsTermOf (Q.term ()) (X.endTerm ha hb α β) ∧
        ∀ C : Set (Bifold X.atlas), (∀ x, r ≤ m.ends.time x → x ∈ C) → Q.IsWithin C := by
  have h {A : BifoldAtlas 3 (𝓡 3) M S} (π : Perturbation A U w) : AllAvoid π univᶜ :=
    List.forall_iff_forall_mem.2 fun _ _ _ _ _ _ h => h trivial
  have h' {A : BifoldAtlas 3 (𝓡 3) M S'} (π : Perturbation A U' w') : AllAvoid π univᶜ :=
    List.forall_iff_forall_mem.2 fun _ _ _ _ _ _ h => h trivial
  obtain ⟨Q, h1, h2, h3, h4, h5⟩ := X.exists_familyOver hα hβ hT hT' hδ hr h0 m
    (Z := fun _ => univ) (fun _ => isClosed_univ) (fun _ => dependsOn_univ _) (h _) (h' _)
  exact ⟨Q, h1, h2, h3, h4, fun C hC => h5 C fun x hx => hC x (m.ends.region_subset hr hx)⟩

end InstantonWeb.CylinderCobordism
