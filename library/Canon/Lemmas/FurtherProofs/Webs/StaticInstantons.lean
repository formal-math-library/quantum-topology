/-
Instantons on cobordisms of webs as connections on one marked bundle.
-/
import Canon.Lemmas.FurtherProofs.Webs.CarriedInstantons
import Canon.Lemmas.FurtherProofs.Webs.CobordismEnds
import Canon.Lemmas.FurtherProofs.Webs.OnBundle

/-!
# Instantons on isomorphic marked bundles

A connection on a marked bundle over a cobordism of webs may be carried to each isomorphic marked
bundle.  If both bundles are pulled back from the slices on the ends, then the isomorphism may be
taken independent of the time far out.

## Main results

* `InstantonWeb.CylinderCobordism.exists_isStaticIso_of_isBundleIso`
* `InstantonWeb.CylinderCobordism.exists_isStaticIso`
-/

open scoped Manifold ContDiff
open Set GaugeAnalysis GaugeAnalysis.BifoldConnection FurtherProofs.Orbifold.Official
open FarTopology.Excision.FrameHolonomy (isBundleIso_star)
open FarTopology.Excision.ParallelFrame (conjTurn)
open GaugeAnalysis.Marking (carriedForm carries_carriedForm isConnection_carriedForm)

noncomputable section

namespace InstantonWeb.CylinderCobordism

/-- Connections carried back along an isomorphism. -/
private theorem carries_carriedForm_star {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}
    {P Q : BifoldBundle A} {τ : FrameZeroForm A} (hτ : P.IsBundleIso Q τ) {B : FrameOneForm A} :
    Carries τ (carriedForm (fun i x => star (τ i x)) B) B := by
  have h := isBundleIso_star hτ
  simpa only [star_star] using carries_symm h.1 h.2.1 (carries_carriedForm (B := B) h)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [Nonempty M] {S U w S' U' w' : Set M}
  {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'} {S₄ U₄ w₄ : Set (ℝ × M)}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}

omit [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [Nonempty M] in
/-- Connections with limits live on pull-backs on the ends. -/
theorem HasLimits.isOverEnds {T : X.Triple} (h : X.HasLimits T) : X.IsOverEnds T :=
  ⟨h.2.2.1.1, ⟨h.2.2.1.2.1, h.2.2.1.2.2.1⟩, h.2.2.2.1, ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩⟩

variable (ha : ∀ i, Convex ℝ (a.atlas.domain i)) (hb : ∀ i, Convex ℝ (b.atlas.domain i))
  {α : MarkedConnection a.atlas U w} {β : MarkedConnection b.atlas U' w'}
  {c : MarkedConnection X.atlas U₄ w₄}

include ha hb in
/-- **Isomorphisms of marked bundles** give isomorphisms of connections which are static far out.
There the slices are those of the given isomorphism at the times `t` and `t'`. -/
theorem exists_isStaticIso_of_isBundleIso (hα : X.left.IsAsymptotic c α (Iic (-1)))
    (hβ : X.right.IsAsymptotic c β (Ici 2)) {T : X.Triple} (hT : X.IsOverEnds T)
    {τ : FrameZeroForm X.atlas} (hτ : c.bundle.IsBundleIso T.1.bundle τ)
    (hs : c.spin.IsCompatible T.1.spin (U₄ \ (S₄ ∪ w₄)) τ) {t t' : ℝ} (ht : t < 0) (ht' : 1 < t') :
    ∃ B α₁ β₁ τ', X.IsStaticIso (c.withForm B, α.withForm α₁, β.withForm β₁) T τ'
      (fun i x => τ (X.left.index i) (timeCons t x))
        fun i x => τ (X.right.index i) (timeCons t' x) := by
  obtain ⟨q, hq, hσ⟩ := (X.bifoldEnds ha hb hα hβ).exists_static (P' := T.1.bundle)
    (Q := fun | .inl _ => T.2.1.bundle | .inr _ => T.2.2.bundle) (fun
      | .inl _ => (Set.ext fun t => by simp : {t : ℝ | 0 < -1 * t} = Iio 0).symm ▸ hT.left
      | .inr _ => (Set.ext fun t => by simp : {t : ℝ | 1 < 1 * t} = Ioi 1).symm ▸ hT.right) hτ
    (t₀ := Sum.elim (fun _ => t) fun _ => t') (fun
      | .inl _ => show 0 < -1 * t by linarith
      | .inr _ => show 1 < 1 * t' by linarith) (r := 1 / 2) (by norm_num)
  have h1 := isBundleIso_trans hq.isBundleIso hτ
  have h2 := isCompatible_trans hτ subset_rfl (hq.isCompatible c.spin _) hs
  have h3 := (X.left.isPiece isOpen_Iio).isBundleIso_slice hα.1 hT.left hτ ht
  have h4 := (X.right.isPiece isOpen_Ioi).isBundleIso_slice hβ.1 hT.right hτ ht'
  exact ⟨⟨_, isConnection_carriedForm (isBundleIso_star h1) T.1.isConnection⟩,
    ⟨_, isConnection_carriedForm (isBundleIso_star h3) T.2.1.isConnection⟩,
    ⟨_, isConnection_carriedForm (isBundleIso_star h4) T.2.2.isConnection⟩, _,
    ⟨hα.1, ⟨hα.2.1, hα.2.2.1⟩, hβ.1, ⟨hβ.2.1, hβ.2.2.1⟩⟩, hT, ⟨h1, carries_carriedForm_star h1, h2⟩,
    ⟨h3, carries_carriedForm_star h3, X.left.isCompatible_slice isOpen_Iio hT.left
      ⟨hα.2.1, hα.2.2.1⟩ hT.left_spin hτ ht (X.marking_left _ ht) hs⟩,
    ⟨h4, carries_carriedForm_star h4, X.right.isCompatible_slice isOpen_Ioi hT.right
      ⟨hβ.2.1, hβ.2.2.1⟩ hT.right_spin hτ ht' (X.marking_right _ ht') hs⟩,
    fun s hs i => hσ (.inl 0) i s (show 0 + 1 / 2 ≤ -1 * s by linarith [show s < -1 / 2 from hs]),
    fun s hs i => hσ (.inr 0) i s (show 1 + 1 / 2 ≤ 1 * s by linarith [show 3 / 2 < s from hs])⟩

include ha hb in
/-- **Connections on isomorphic marked bundles** are isomorphic to connections on one of them, by
isomorphisms which are static far out. -/
theorem exists_isStaticIso (hα : X.left.IsAsymptotic c α (Iic (-1)))
    (hβ : X.right.IsAsymptotic c β (Ici 2)) {T : X.Triple} (hT : X.IsOverEnds T)
    (hc : X.IsOn c T) : ∃ B α₁ β₁ τ σ σ',
      X.IsStaticIso (c.withForm B, α.withForm α₁, β.withForm β₁) T τ σ σ' :=
  have ⟨_, hτ, hs⟩ := hc
  have ⟨B, α₁, β₁, τ, h⟩ := exists_isStaticIso_of_isBundleIso ha hb hα hβ hT hτ hs neg_one_lt_zero
    one_lt_two
  ⟨B, α₁, β₁, τ, _, _, h⟩

end InstantonWeb.CylinderCobordism
