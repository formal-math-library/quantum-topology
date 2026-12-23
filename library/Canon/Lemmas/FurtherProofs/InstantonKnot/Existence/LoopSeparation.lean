/-
Finitely many loops whose transports separate a connection from others.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.LoopVariation

/-!
# Connections which loops separate

Finitely many loops separate a connection from others if the real parts of their transports keep a
distance.  Loops separate an irreducible connection from a compact piece of a path which does not
meet its gauge class, and from the end of a path with another limit.

## Main definition

* `FurtherProofs.InstantonKnot.IsSeparated e B S`: finitely many loops separate `B` from the
  connections in `S`.

## Main results

* `FurtherProofs.InstantonKnot.IsSeparated.union`: unions.
* `FurtherProofs.InstantonKnot.isSeparated_image`: compact pieces of paths.
* `FurtherProofs.InstantonKnot.exists_isSeparated_image`: ends of paths.
* `FurtherProofs.InstantonKnot.exists_loop_cutOff`: functions of the transports which are one at a
  connection and zero near those from which the loops separate it.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- **A cut-off**: a function of the real parts of the transports round finitely many loops that is
one at a connection and zero near those from which the loops separate it. -/
theorem exists_loop_cutOff {B : Form M} {n : ℕ} {c : Fin n → ℝ → M} {S : Set (Form M)} {η : ℝ}
    (hη : 0 < η) (hsep : ∀ γ ∈ S, η ≤ ∑ j, ((curveTransport e γ (c j) 1).re -
      (curveTransport e B (c j) 1).re) ^ 2) :
    ∃ κ : (Fin n → ℍ[ℝ]) → ℝ, ContDiff ℝ ∞ κ ∧ (∀ v, κ v ∈ Icc (0 : ℝ) 1) ∧
      (∀ v v', (∀ j, (v j).re = (v' j).re) → κ v = κ v') ∧
      κ (fun j => curveTransport e B (c j) 1) = 1 ∧
      ∀ γ ∈ S, ∀ v₀, (∀ j, (v₀ j).re = (curveTransport e γ (c j) 1).re) →
        ∀ᶠ v in 𝓝 v₀, κ v = 0 := by
  let R : (Fin n → ℍ[ℝ]) → ℝ := fun v => ∑ j, ((v j).re - (curveTransport e B (c j) 1).re) ^ 2
  have hre : ∀ j, ContDiff ℝ ∞ fun v : Fin n → ℍ[ℝ] => (v j).re := fun j => by
    have h : ∀ q : ℍ[ℝ], q.re = innerSL ℝ (1 : ℍ[ℝ]) q := fun q => by simp [Quaternion.inner_def]
    simp only [h]
    exact (innerSL ℝ (1 : ℍ[ℝ])).contDiff.comp (contDiff_apply ℝ ℍ[ℝ] j)
  have hR : ContDiff ℝ ∞ R := ContDiff.sum fun j _ => ((hre j).sub contDiff_const).pow 2
  refine ⟨fun v => Real.smoothTransition (1 - 2 * R v / η),
    Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_const.mul hR).div_const _)),
    fun v => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun v v' h => by simp only [R, h], ?_, fun γ hγ v₀ hv₀ => ?_⟩
  · simp [R]
  · have h1 : η ≤ R v₀ := by
      simp only [R, hv₀]
      exact hsep γ hγ
    refine (hR.continuous.continuousAt.eventually
      (lt_mem_nhds ((half_lt_self hη).trans_le h1))).mono fun v hv => ?_
    refine Real.smoothTransition.zero_of_nonpos ?_
    rw [sub_nonpos, le_div_iff₀ hη]
    linarith

/-- Finitely many loops separate the connection `B` from those in `S`. -/
def IsSeparated (B : Form M) (S : Set (Form M)) : Prop :=
  ∃ (x₁ : M) (n : ℕ) (c : Fin n → ℝ → M), (∀ j, IsFlatPath x₁ x₁ (c j)) ∧ ∃ η > 0, ∀ γ ∈ S,
    η ≤ ∑ j, ((curveTransport e γ (c j) 1).re - (curveTransport e B (c j) 1).re) ^ 2

variable {e} {A : ℝ → Form M} {B : Form M} {S S' : Set (Form M)}

theorem IsSeparated.mono (h : IsSeparated e B S) (hS : S' ⊆ S) : IsSeparated e B S' := by
  obtain ⟨x₁, n, c, hc, η, hη, h⟩ := h
  exact ⟨x₁, n, c, hc, η, hη, fun γ hγ => h γ (hS hγ)⟩

/-- The empty set. -/
private theorem isSeparated_empty [Nonempty M] : IsSeparated e B ∅ :=
  ⟨Classical.arbitrary M, 0, Fin.elim0, fun j => j.elim0, 1, one_pos, by simp⟩

/-- One loop. -/
private theorem isSeparated_of_loop {x₁ : M} {c : ℝ → M} (hc : IsFlatPath x₁ x₁ c) {η : ℝ}
    (hη : 0 < η)
    (h : ∀ γ ∈ S, η ≤ ((curveTransport e γ c 1).re - (curveTransport e B c 1).re) ^ 2) :
    IsSeparated e B S :=
  ⟨x₁, 1, fun _ => c, fun _ => hc, η, hη, by simpa using h⟩

variable [PreconnectedSpace M]

/-- **Unions.** -/
theorem IsSeparated.union (hS' : ∀ γ ∈ S', IsConnection γ) (hB : IsConnection B)
    (h : IsSeparated e B S) (h' : IsSeparated e B S') : IsSeparated e B (S ∪ S') := by
  obtain ⟨x, n, c, hc, η, hη, h⟩ := h
  obtain ⟨x', n', c', hc', η', hη', h'⟩ := h'
  choose d hd hdre using fun j => exists_loop_re_eq e (hc' j) x
  refine ⟨x, n + n', Fin.append c d, Fin.addCases (by simpa using hc) (by simpa using hd),
    min η η', lt_min hη hη', fun γ hγ => ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rcases hγ with hγ | hγ
  · exact (min_le_left _ _).trans ((h γ hγ).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => sq_nonneg _)))
  · simp only [hdre _ B hB, hdre _ γ (hS' γ hγ)]
    exact (min_le_right _ _).trans ((h' γ hγ).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => sq_nonneg _)))

/-- A loop which separates connections that are not equivalent. -/
private theorem exists_loop (hB : IsConnection B) (hirr : IsIrreducible e B) {γ : Form M}
    (hγ : IsConnection γ) (hne : ∀ g ∈ gaugeGroup M, gaugeTransform e g B ≠ γ) (x₀ : M) :
    ∃ c, IsFlatPath x₀ x₀ c ∧
      0 < ((curveTransport e γ c 1).re - (curveTransport e B c 1).re) ^ 2 := by
  by_contra! h
  obtain ⟨g, hg, hgB⟩ := exists_gauge_of_re_transport_eq e hB hirr hγ x₀ fun c hc =>
    sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (h c hc) (sq_nonneg _)))
  exact hne g hg hgB

/-- **Compact pieces of paths.** -/
theorem isSeparated_image [Nonempty M] (hB : IsConnection B) (hirr : IsIrreducible e B)
    (hA : IsSmoothPath A) (hA' : ∀ t, IsConnection (A t)) {K : Set ℝ} (hK : IsCompact K)
    (hne : ∀ t ∈ K, ∀ g ∈ gaugeGroup M, gaugeTransform e g B ≠ A t) :
    IsSeparated e B (A '' K) := by
  refine hK.induction_on (p := fun s => IsSeparated e B (A '' s)) ?_
    (fun s t hst h => h.mono (image_mono hst)) (fun s t hs ht => ?_) fun t ht => ?_
  · rw [image_empty]
    exact isSeparated_empty
  · rw [image_union]
    exact hs.union (forall_mem_image.2 fun t _ => hA' t) hB ht
  · obtain ⟨c, hc, h⟩ := exists_loop hB hirr (hA' t) (hne t ht) (Classical.arbitrary M)
    have h1 : Continuous fun t => ((curveTransport e (A t) c 1).re -
        (curveTransport e B c 1).re) ^ 2 :=
      ((Quaternion.continuous_re.comp ((contDiff_curveTransport_time e hc.1 hA' hA).comp
        (f := fun t : ℝ => ((1 : ℝ), t)) (by fun_prop)).continuous).sub continuous_const).pow 2
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (h1.continuousAt.eventually
      (eventually_ge_nhds (half_lt_self h))), isSeparated_of_loop hc (half_pos h) ?_⟩
    exact forall_mem_image.2 fun s hs => hs

/-- **Ends of paths.** -/
theorem exists_isSeparated_image [Nonempty M] {γ : Form M} (hB : IsConnection B)
    (hirr : IsIrreducible e B) (hA' : ∀ t, IsConnection (A t)) (hγ : IsConnection γ) {l : Filter ℝ}
    (hl : ∀ a, TendstoUniformly (fun t => A t a) (γ a) l)
    (hne : ∀ g ∈ gaugeGroup M, gaugeTransform e g B ≠ γ) :
    ∃ s ∈ l, IsSeparated e B (A '' s) := by
  obtain ⟨c, hc, h⟩ := exists_loop hB hirr hγ hne (Classical.arbitrary M)
  have h1 : Tendsto (fun t => ((curveTransport e (A t) c 1).re -
      (curveTransport e B c 1).re) ^ 2) l
      (𝓝 (((curveTransport e γ c 1).re - (curveTransport e B c 1).re) ^ 2)) :=
    ((((Quaternion.continuous_re.sub continuous_const).pow 2).tendsto _).comp
      (tendsto_curveTransport_uniform e hc.1 hA' hγ hl) :)
  exact ⟨_, h1.eventually (eventually_ge_nhds (half_lt_self h)),
    isSeparated_of_loop hc (half_pos h) (forall_mem_image.2 fun s hs => hs)⟩

end FurtherProofs.InstantonKnot
