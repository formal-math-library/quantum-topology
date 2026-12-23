/-
Orbifold charts of the classes at representations with minimal infinitesimal centraliser.
-/
import Canon.Lemmas.Goldman.Ergodicity.CohomologyDim
import Canon.Lemmas.Goldman.Ergodicity.SliceTransfer

/-!
# Orbifold charts

Near a representation with minimal infinitesimal centraliser a slice chart can be shrunk to be
invariant under the stabiliser, whose action on the parameters is trivial on the centre.  The
classes are then the orbits of this finite action, open sets of parameters have open classes, and
the velocities at the representation identify the parameters with the first cohomology.

## Main results

* `Goldman.IsSliceChart.exists_stabiliserAction`: the invariant domain and the action.
* `Goldman.exists_orbifoldChart`: the orbifold chart.
-/

open Set Filter Function LieGroup.ChartCalculus
open CharacterVariety (HomConj)
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Goldman

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π] {d : ℕ}

/-- **The action of the stabiliser on a slice.**  Around the centre of a slice chart there are an
open set of parameters and an action on it of the stabiliser, smooth, trivial on the centre, whose
orbits are the classes. -/
theorem IsSliceChart.exists_stabiliserAction {D₀ : Set (EuclideanSpace ℝ (Fin d))}
    {σ : EuclideanSpace ℝ (Fin d) → (π →* G)} (hS : IsSliceChart E D₀ σ)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ D₀) :
    ∃ (D : Set (EuclideanSpace ℝ (Fin d)))
      (a : G → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      IsOpen D ∧ p ∈ D ∧ D ⊆ D₀ ∧
      (∀ k, conjHom k (σ p) = σ p → MapsTo (a k) D D ∧ a k p = p ∧
        ContDiffOn ℝ ∞ (a k) D ∧
        ∃ κ : EuclideanSpace ℝ (Fin d) → G,
          ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ∞ κ p ∧ κ p = k ∧
          ∀ᶠ w in 𝓝 p, conjHom (κ w) (σ w) = σ (a k w)) ∧
      (∀ k ∈ Subgroup.center G, EqOn (a k) id D) ∧
      (∀ k l, conjHom k (σ p) = σ p → conjHom l (σ p) = σ p →
        EqOn (a (k * l)) (a k ∘ a l) D) ∧
      ∀ q ∈ D, ∀ q' ∈ D, HomConj.mk (σ q) = HomConj.mk (σ q') ↔
        ∃ k, conjHom k (σ p) = σ p ∧ a k q = q' := by
  classical
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  set S : Set G := {k | conjHom k (σ p) = σ p} with hSdef
  have hcentre : ∀ z ∈ Subgroup.center G, ∀ φ : π →* G, conjHom z φ = φ := fun z hz φ =>
    conjHom_eq_self_iff.2 fun γ => (Subgroup.mem_center_iff.1 hz (φ γ)).symm
  have hSmul : ∀ {k l}, k ∈ S → l ∈ S → k * l ∈ S := fun {k l} hk hl => by
    show conjHom _ _ = _
    rw [conjHom_mul, show conjHom l (σ p) = σ p from hl]
    exact hk
  -- small neighbourhoods of `1`
  obtain ⟨N, hN, huniq⟩ := hS.unique
  have hdiv : ContinuousAt (fun x : G × G => x.1 * x.2⁻¹) ((1 : G), (1 : G)) :=
    (continuous_fst.mul continuous_snd.inv).continuousAt
  obtain ⟨A, hA, A', hA', hAA⟩ :=
    mem_nhds_prod_iff.1 (hdiv.preimage_mem_nhds (by simpa using hN))
  set N₁ := interior (A ∩ A')
  have hN₁ : IsOpen N₁ := isOpen_interior
  have hN₁1 : (1 : G) ∈ N₁ := mem_interior_iff_mem_nhds.2 (inter_mem hA hA')
  have hN₁N : ∀ x ∈ N₁, ∀ y ∈ N₁, x * y⁻¹ ∈ N := fun x hx y hy => by
    simpa using hAA (Set.mk_mem_prod (interior_subset hx).1 (interior_subset hy).2)
  obtain ⟨M, hM, M', hM', hMM⟩ := mem_nhds_prod_iff.1
    ((continuous_mul (M := G)).continuousAt (x := ((1 : G), (1 : G))) |>.preimage_mem_nhds
      (by simpa using hN₁.mem_nhds hN₁1))
  have hconj : ∀ᶠ x in 𝓝 (1 : G), ∀ k ∈ (univ : Set G), k * x * k⁻¹ ∈ M ∩ M' ∩ N₁ := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun k _ => ?_
    have hc : Continuous fun z : G × G => z.2 * z.1 * z.2⁻¹ := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds
      (by simpa using inter_mem (inter_mem hM hM') (hN₁.mem_nhds hN₁1))
  obtain ⟨N₂, hN₂sub, hN₂, hN₂1⟩ := eventually_nhds_iff.1 hconj
  have hN₂N₁ : ∀ x ∈ N₂, x ∈ N₁ := fun x hx => by simpa using (hN₂sub x hx 1 trivial).2
  have hprod : ∀ x ∈ N₂, ∀ y ∈ N₂, ∀ k, x * (k * y * k⁻¹) ∈ N₁ := fun x hx y hy k => by
    simpa using hMM (Set.mk_mem_prod (show x ∈ M by simpa using (hN₂sub x hx 1 trivial).1.1)
      (hN₂sub y hy k trivial).1.2)
  -- two parameters joined by conjugators near the same element agree
  have hsame : ∀ {k q q₁ q₂}, ∀ x₁ ∈ N₁, ∀ x₂ ∈ N₁, q₁ ∈ D₀ → q₂ ∈ D₀ →
      conjHom (x₁ * k) (σ q) = σ q₁ → conjHom (x₂ * k) (σ q) = σ q₂ → q₁ = q₂ := by
    intro k q q₁ q₂ x₁ h₁ x₂ h₂ hq₁ hq₂ e₁ e₂
    refine (huniq _ (hN₁N x₂ h₂ x₁ h₁) q₁ hq₁ q₂ hq₂ ?_).1
    rw [← e₁, ← conjHom_mul, ← e₂]
    congr 1
    group
  let a : G → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun k q =>
    if h : ∃ q' ∈ D₀, ∃ x ∈ N₁, conjHom (x * k) (σ q) = σ q' then h.choose else q
  have ha : ∀ {k q q'}, q' ∈ D₀ → ∀ x ∈ N₁, conjHom (x * k) (σ q) = σ q' → a k q = q' := by
    intro k q q' hq' x hx e
    have h : ∃ q' ∈ D₀, ∃ x ∈ N₁, conjHom (x * k) (σ q) = σ q' := ⟨q', hq', x, hx, e⟩
    show dite _ _ _ = _
    rw [dif_pos h]
    obtain ⟨hc, x', hx', e'⟩ := h.choose_spec
    exact hsame x' hx' x hx hc hq' e' e
  -- representatives of the stabiliser modulo the centre
  obtain ⟨R, hRS, hR⟩ : ∃ R : Finset G, (∀ r ∈ R, r ∈ S) ∧
      ∀ k ∈ S, ∃ r ∈ R, r⁻¹ * k ∈ Subgroup.center G := by
    have hfin := (mem_minimal_iff_finite_stabiliser (σ p)).1 (hS.mem_minimal p hp)
    have hrep : ∀ c ∈ hfin.toFinset, ∃ r ∈ S, (r : G ⧸ Subgroup.center G) = c := fun c hc => by
      obtain ⟨r, hr, hrc⟩ := hfin.mem_toFinset.1 hc
      exact ⟨r, hr, hrc⟩
    choose f hf hf' using hrep
    refine ⟨hfin.toFinset.attach.image fun c => f c.1 c.2, fun r hr => ?_, fun k hk => ?_⟩
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hr
      exact hf _ _
    · have hc : (k : G ⧸ Subgroup.center G) ∈ hfin.toFinset := hfin.mem_toFinset.2 ⟨k, hk, rfl⟩
      exact ⟨f _ hc, Finset.mem_image.2 ⟨⟨_, hc⟩, Finset.mem_attach _ _, rfl⟩,
        QuotientGroup.eq.1 (hf' _ hc)⟩
  -- the parameters on which every element of the stabiliser acts
  have hact₀ : ∀ᶠ q in 𝓝 p, ∀ r ∈ R, ∃ q' ∈ D₀, ∃ x ∈ N₂, conjHom (x * r) (σ q) = σ q' := by
    refine (eventually_all_finset R).2 fun r hr => ?_
    obtain ⟨s, κ, -, -, hκ, hκ1, hev⟩ :=
      hS.lift σ p (hS.contMDiffAt p hp) p hp r (hRS r hr)
    filter_upwards [hev, hκ.continuousAt.preimage_mem_nhds
      (hN₂.mem_nhds (by rw [hκ1]; exact hN₂1))] with q hq hqN
    exact ⟨s q, hq.1, κ q, hqN, hq.2.1⟩
  -- the conjugations between nearby parameters are near the stabiliser
  have hsep : ∀ᶠ qq in 𝓝 (p, p), ∀ h : G, conjHom h (σ qq.1) = σ qq.2 →
      ∃ x ∈ N₂, ∃ k ∈ S, h = x * k := by
    set O : Set G := {h | ∃ x ∈ N₂, ∃ k ∈ S, h = x * k}
    have hO : IsOpen O := by
      rw [show O = ⋃ k ∈ S, (fun h => h * k⁻¹) ⁻¹' N₂ by
        ext h
        simp only [mem_iUnion, mem_preimage, exists_prop]
        exact ⟨fun ⟨x, hx, k, hk, e⟩ => ⟨k, hk, by rwa [e, mul_inv_cancel_right]⟩,
          fun ⟨k, hk, hx⟩ => ⟨_, hx, k, hk, (inv_mul_cancel_right h k).symm⟩⟩]
      exact isOpen_biUnion fun k _ => hN₂.preimage (continuous_mul_const _)
    have hK := hO.isClosed_compl.isCompact
    refine (hK.eventually_forall_of_forall_eventually (P := fun qq h =>
      conjHom h (σ qq.1) ≠ σ qq.2) fun h hh => ?_).mono
        fun qq hqq h e => by_contra fun hn => hqq h hn e
    have hne : conjHom h (σ p) ≠ σ p := fun e =>
      hh ⟨1, hN₂1, h, e, (one_mul h).symm⟩
    obtain ⟨γ, hγ⟩ : ∃ γ, conjHom h (σ p) γ ≠ σ p γ := not_forall.1 fun H => hne (MonoidHom.ext H)
    have hc : ContinuousAt (fun z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × G =>
        (conjHom z.2 (σ z.1.1) γ, σ z.1.2 γ)) ((p, p), h) := by
      have h1 : ContinuousAt (fun z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × G =>
          σ z.1.1 γ) ((p, p), h) :=
        ContinuousAt.comp (g := fun w => σ w γ) (f := fun z : (EuclideanSpace ℝ (Fin d) × _) × G => z.1.1)
          (hS.contMDiffAt p hp γ).continuousAt (continuousAt_fst.comp continuousAt_fst)
      have h2 : ContinuousAt (fun z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × G =>
          σ z.1.2 γ) ((p, p), h) :=
        ContinuousAt.comp (g := fun w => σ w γ) (f := fun z : (_ × EuclideanSpace ℝ (Fin d)) × G => z.1.2)
          (hS.contMDiffAt p hp γ).continuousAt (continuousAt_snd.comp continuousAt_fst)
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact ((continuousAt_snd.mul h1).mul continuousAt_snd.inv).prodMk h2
    filter_upwards [hc.preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds hγ)] with z hz e
    exact hz (DFunLike.congr_fun e γ)
  obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := mem_nhds_prod_iff.1 hsep
  obtain ⟨D₂, hD₂sub, hD₂, hpD₂⟩ := eventually_nhds_iff.1
    (((Filter.eventually_of_mem (inter_mem hU₁ hU₂) fun q h => h).and hact₀).and
      (hS.isOpen.eventually_mem hp))
  have hact : ∀ k ∈ S, ∀ q ∈ D₂,
      ∃ x ∈ N₂, a k q ∈ D₀ ∧ conjHom (x * k) (σ q) = σ (a k q) := by
    intro k hk q hq
    obtain ⟨r, hr, hz⟩ := hR k hk
    obtain ⟨q', hq', x, hx, e⟩ := (hD₂sub q hq).1.2 r hr
    have e' : conjHom (x * k) (σ q) = σ q' := by
      rw [show x * k = x * r * (r⁻¹ * k) by group, conjHom_mul, hcentre _ hz]
      exact e
    rw [ha hq' x (hN₂N₁ x hx) e']
    exact ⟨x, hx, hq', e'⟩
  have hsmooth : ∀ k ∈ S, ∀ q ∈ D₂, ContDiffAt ℝ ∞ (a k) q := by
    intro k hk q hq
    obtain ⟨x, hx, hq', e⟩ := hact k hk q hq
    obtain ⟨s, κ, hs, -, hκ, hκ1, hev⟩ :=
      hS.lift σ q (hS.contMDiffAt q (hD₂sub q hq).2) _ hq' _ e
    refine hs.congr_of_eventuallyEq ?_
    filter_upwards [hev, (hκ.continuousAt.mul continuousAt_const).preimage_mem_nhds
      (hN₁.mem_nhds (show κ q * x ∈ N₁ by rw [hκ1, one_mul]; exact hN₂N₁ x hx))] with w hw hwN
    refine ha hw.1 _ hwN ?_
    show conjHom (κ w * x * k) _ = _
    rw [mul_assoc]
    exact hw.2.1
  let D : Set (EuclideanSpace ℝ (Fin d)) := D₂ ∩ ⋂ r ∈ R, D₂ ∩ a r ⁻¹' D₂
  have hDD₂ : D ⊆ D₂ := inter_subset_left
  have haz : ∀ {r k q}, r ∈ S → k ∈ S → r⁻¹ * k ∈ Subgroup.center G → q ∈ D₂ →
      a k q = a r q := by
    intro r k q hr _ hz hq
    obtain ⟨x, hx, hq', e⟩ := hact r hr q hq
    refine ha hq' x (hN₂N₁ x hx) ?_
    rw [show x * k = x * r * (r⁻¹ * k) by group, conjHom_mul, hcentre _ hz]
    exact e
  have hDmem : ∀ {q}, q ∈ D → ∀ k ∈ S, a k q ∈ D₂ := by
    intro q hq k hk
    obtain ⟨r, hr, hz⟩ := hR k hk
    rw [haz (hRS r hr) hk hz hq.1]
    exact (mem_iInter₂.1 hq.2 r hr).2
  have hcomp : ∀ k ∈ S, ∀ l ∈ S, ∀ q ∈ D, a (k * l) q = a k (a l q) := by
    intro k hk l hl q hq
    obtain ⟨y, hy, -, e⟩ := hact l hl q hq.1
    obtain ⟨x, hx, hq'', e'⟩ := hact k hk _ (hDmem hq l hl)
    refine ha hq'' _ (hprod x hx y hy k) ?_
    rw [show x * (k * y * k⁻¹) * (k * l) = x * k * (y * l) by group, conjHom_mul, e, e']
  have hfix : ∀ k ∈ S, a k p = p := fun k hk =>
    ha hp 1 hN₁1 (by rw [one_mul]; exact hk)
  have hD : IsOpen D := by
    refine hD₂.inter (isOpen_biInter_finset fun r hr => ?_)
    exact ContinuousOn.isOpen_inter_preimage (fun q hq =>
      (hsmooth r (hRS r hr) q hq).continuousAt.continuousWithinAt) hD₂ hD₂
  have hpD : p ∈ D :=
    ⟨hpD₂, mem_iInter₂.2 fun r hr => ⟨hpD₂, by
      show a r p ∈ D₂
      rwa [hfix r (hRS r hr)]⟩⟩
  refine ⟨D, a, hD, hpD, fun q hq => (hD₂sub q hq.1).2, fun k hk => ⟨fun q hq => ?_, hfix k hk,
    fun q hq => (hsmooth k hk q hq.1).contDiffWithinAt, ?_⟩, fun z hz q hq => ?_,
    fun k l hk hl q hq => hcomp k hk l hl q hq, fun q hq q' hq' => ⟨fun h => ?_, ?_⟩⟩
  · refine ⟨hDmem hq k hk, mem_iInter₂.2 fun r hr => ⟨hDmem hq k hk, ?_⟩⟩
    show a r (a k q) ∈ D₂
    rw [← hcomp r (hRS r hr) k hk q hq]
    exact hDmem hq _ (hSmul (hRS r hr) hk)
  · obtain ⟨s, κ, -, -, hκ, hκ1, hev⟩ := hS.lift σ p (hS.contMDiffAt p hp) p hp k hk
    refine ⟨fun w => κ w * k, hκ.mul contMDiffAt_const, by simp [hκ1], ?_⟩
    filter_upwards [hev, hκ.continuousAt.preimage_mem_nhds
      (hN₁.mem_nhds (by rw [hκ1]; exact hN₁1))] with w hw hwN
    rw [ha hw.1 _ hwN hw.2.1]
    exact hw.2.1
  · exact ha (hD₂sub q hq.1).2 1 hN₁1 (by simp [hcentre z hz])
  · obtain ⟨k, hk⟩ := homConj_mk_eq_iff.1 h
    obtain ⟨x, hx, l, hl, rfl⟩ :=
      hU (Set.mk_mem_prod (hD₂sub q hq.1).1.1.1 (hD₂sub q' hq'.1).1.1.2) k hk
    exact ⟨l, hl, ha (hD₂sub q' hq'.1).2 x (hN₂N₁ x hx) hk⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨x, -, -, e⟩ := hact k hk q hq.1
    exact homConj_mk_eq_iff.2 ⟨_, e⟩

variable {g : ℕ} (e : π ≃* SurfaceGroup g) (B : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b)
  (hsym : ∀ a b : E, B a b = B b a) (hnd : ∀ a, (∀ b, B a b = 0) → a = 0)

include e B hB hsym hnd in
/-- **Orbifold charts.**  At a representation `φ` with minimal infinitesimal centraliser the
classes near that of `φ` are the orbits of the stabiliser on an open set of parameters.  The
velocities at `φ` identify the parameters with the first cohomology, the derivative of the action
with the adjoint action, and smooth families through these classes lift. -/
theorem exists_orbifoldChart {φ : π →* G}
    (hφ : φ ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π) :
    letI := homConjTopology π G
    ∃ (D : Set (EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g))))
      (σ : EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g)) → (π →* G))
      (a : G → EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g)) →
        EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g))),
      IsOpen D ∧ 0 ∈ D ∧ σ 0 = φ ∧
      (∀ q ∈ D, σ q ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π) ∧
      (∀ γ, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g))) 𝓘(ℝ, E) ∞
        (fun q => σ q γ) D) ∧
      (∀ k, conjHom k φ = φ → MapsTo (a k) D D ∧ a k 0 = 0 ∧ ContDiffOn ℝ ∞ (a k) D ∧
        ∀ v, ∃ X : E, ∀ γ,
          chartAd 𝓘(ℝ, E) k (rightLogDeriv 𝓘(ℝ, E) (fun q => σ q γ) 0 v) =
            rightLogDeriv 𝓘(ℝ, E) (fun q => σ q γ) 0 (fderiv ℝ (a k) 0 v) +
              (chartAd 𝓘(ℝ, E) (φ γ) X - X)) ∧
      (∀ k ∈ Subgroup.center G, EqOn (a k) id D) ∧
      (∀ k l, conjHom k φ = φ → conjHom l φ = φ → EqOn (a (k * l)) (a k ∘ a l) D) ∧
      (∀ q ∈ D, ∀ q' ∈ D, HomConj.mk (σ q) = HomConj.mk (σ q') ↔
        ∃ k, conjHom k φ = φ ∧ a k q = q') ∧
      (∀ O ⊆ D, IsOpen O → IsOpen ((fun q => HomConj.mk (σ q)) '' O)) ∧
      (∀ (ρ : EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g)) → (π →* G))
        (y : EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g))),
        (∀ γ, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g))) 𝓘(ℝ, E) ∞
          (fun w => ρ w γ) y) →
        ∀ q ∈ D, HomConj.mk (ρ y) = HomConj.mk (σ q) →
          ∃ s : EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g)) →
              EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g)),
            ContDiffAt ℝ ∞ s y ∧ s y = q ∧
            ∀ᶠ w in 𝓝 y, s w ∈ D ∧ HomConj.mk (ρ w) = HomConj.mk (σ (s w))) ∧
      ∀ u : π → E, (∀ γ δ, u (γ * δ) = u γ + chartAd 𝓘(ℝ, E) (φ γ) (u δ)) →
        ∃! v, ∃ X : E, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => σ q γ) 0 v +
          (chartAd 𝓘(ℝ, E) (φ γ) X - X) := by
  let _ := homTopology π G
  let _ := homConjTopology π G
  obtain ⟨D₀, σ, hD₀, h0, hσ0, hW, hsm, hlift, huniq, hop⟩ :=
    exists_sliceChart e B hB hsym hnd hφ
  have hS : IsSliceChart E D₀ σ := ⟨hD₀, hW, hsm, fun ρ y => hlift ρ y, huniq, hop⟩
  obtain ⟨D, a, hD, h0D, hDD₀, hact, hZ, hmul, hiff⟩ := hS.exists_stabiliserAction h0
  rw [hσ0] at hact hmul hiff
  -- the velocity in a direction
  let U := fun (v : EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g))) γ =>
    rightLogDeriv 𝓘(ℝ, E) (fun q => σ q γ) 0 v
  refine ⟨D, σ, a, hD, h0D, hσ0, fun q hq => hW q (hDD₀ hq),
    fun γ q hq => (hsm q (hDD₀ hq) γ).contMDiffWithinAt, fun k hk => ?_, hZ, hmul, hiff,
    fun O hO hOo => ?_, fun ρ y hρ q hq h => ?_, fun u hu => ?_⟩
  · obtain ⟨hmaps, hfix, hcd, κ, hκ, hκ0, hev⟩ := hact k hk
    refine ⟨hmaps, hfix, hcd, fun v => ⟨rightLogDeriv 𝓘(ℝ, E) κ 0 v, fun γ => ?_⟩⟩
    have h1 := rightLogDeriv_conjHom hκ (hsm 0 (hDD₀ h0D)) γ v
    rw [rightLogDeriv_congr 𝓘(ℝ, E) (y := fun w => σ (a k w) γ)
        (hev.mono fun w hw => DFunLike.congr_fun hw γ),
      rightLogDeriv_comp 𝓘(ℝ, E) (y := fun w => σ w γ)
        (by rw [hfix]; exact hsm 0 (hDD₀ h0D) γ)
        ((hcd.contDiffAt (hD.mem_nhds h0D)).differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, hfix, hκ0, hσ0, hk] at h1
    show _ = U _ γ + _
    rw [show U (fderiv ℝ (a k) 0 v) γ = _ from h1]
    abel
  · refine isOpen_coinduced.2 ?_
    convert hop O (hO.trans hDD₀) hOo using 1
    ext ρ
    simp only [mem_preimage, mem_image, mem_ofPred_eq, homConj_mk_eq_iff]
    exact ⟨fun ⟨q, hq, k, hk⟩ => ⟨k, q, hq, hk⟩, fun ⟨k, q, hq, hk⟩ => ⟨q, hq, k, hk⟩⟩
  · obtain ⟨k, hk⟩ := homConj_mk_eq_iff.1 h
    obtain ⟨s, κ, hs, hsy, -, -, hev⟩ := hlift ρ y hρ q (hDD₀ hq) k hk
    exact ⟨s, hs, hsy, (hev.and (hs.continuousAt.preimage_mem_nhds
      (hD.mem_nhds (by rwa [hsy])))).mono fun w hw =>
        ⟨hw.2, homConj_mk_eq_iff.2 ⟨_, hw.1.2.1⟩⟩⟩
  · -- every cocycle is a velocity up to a coboundary
    have hsurj : ∀ u : π → E, (∀ γ δ, u (γ * δ) = u γ + chartAd 𝓘(ℝ, E) (φ γ) (u δ)) →
        ∃ v, ∃ X : E, ∀ γ, u γ = U v γ + (chartAd 𝓘(ℝ, E) (φ γ) X - X) := by
      intro u hu
      obtain ⟨c, hc, hc0, hcu⟩ := exists_smoothCurve_velocity_eq e B hB hsym hnd
        (U := univ) isOpen_univ ⟨φ, trivial⟩ hφ hu
      have hc0' : (c 0).1 = φ := congrArg Subtype.val hc0
      have hcs : ∀ γ, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t => (c t).1 γ) 0 := hc.contMDiffAt
      obtain ⟨s, κ, hs, hs0, hκ, hκ0, hev⟩ :=
        hlift (fun t => (c t).1) 0 hcs 0 h0 1 (by simp [hc0', hσ0])
      refine ⟨fderiv ℝ s 0 1, rightLogDeriv 𝓘(ℝ, E) κ 0 1, fun γ => ?_⟩
      have h1 := rightLogDeriv_conjHom hκ hcs γ 1
      rw [rightLogDeriv_congr 𝓘(ℝ, E) (y := fun t => σ (s t) γ)
          (hev.mono fun w hw => by simpa using DFunLike.congr_fun hw.2.1 γ),
        rightLogDeriv_comp 𝓘(ℝ, E) (y := fun w => σ w γ) (by rw [hs0]; exact hsm 0 h0 γ)
          (hs.differentiableAt (by simp)),
        ContinuousLinearMap.comp_apply, hs0, hκ0, hcu γ, conjHom_one, hc0', chartAd_one,
        ContinuousLinearMap.id_apply] at h1
      rw [show U (fderiv ℝ s 0 1) γ = _ from h1]
      abel
    have hU : ∀ v γ δ, U v (γ * δ) = U v γ + chartAd 𝓘(ℝ, E) (φ γ) (U v δ) := fun v γ δ => by
      rw [← hσ0]
      exact DFunLike.congr_fun (rightLogDeriv_map_mul 𝓘(ℝ, E) (hsm 0 h0) γ δ) v
    choose L hL using fun v => exists_cocycleValues_eq (hU v)
    have hinj : ∀ u v : groupCohomology.cocycles₁ (adRep ℝ E φ),
        cocycleValues φ u = cocycleValues φ v → u = v :=
      fun u v h => Subtype.ext (funext fun γ => congrFun h γ)
    let Lₗ : EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g)) →ₗ[ℝ]
        groupCohomology.H1 (adRep ℝ E φ) := (groupCohomology.H1π (adRep ℝ E φ)).hom.comp
      { toFun := L
        map_add' := fun v w => hinj _ _ (funext fun γ => by
          rw [map_add, Pi.add_apply, hL, hL, hL]
          exact map_add _ v w)
        map_smul' := fun r v => hinj _ _ (funext fun γ => by
          rw [RingHom.id_apply, map_smul, Pi.smul_apply, hL, hL]
          exact map_smul _ r v) }
    have hLsurj : Surjective Lₗ := fun c => by
      obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective
        (groupCohomology.H1π (adRep ℝ E φ))).1 inferInstance c
      obtain ⟨v, X, hv⟩ := hsurj _ (cocycleValues_mul w)
      refine ⟨v, ?_⟩
      show groupCohomology.H1π _ (L v) = _
      rw [← sub_eq_zero, ← map_sub]
      refine (H1π_eq_zero_iff_cocycleValues _).2 ⟨-X, fun γ => ?_⟩
      rw [map_sub, Pi.sub_apply, hL, hv γ, map_neg]
      abel
    have : FiniteDimensional ℝ (groupCohomology.H1 (adRep ℝ E φ)) :=
      Module.Finite.of_surjective Lₗ hLsurj
    have hLinj : Injective Lₗ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_euclideanSpace_fin]
          exact (finrank_H1_eq_orbitSpaceDim e B hB hsym hnd hφ).symm)).2 hLsurj
    refine ExistsUnique.intro _ (hsurj u hu).choose_spec fun v hv => ?_
    obtain ⟨X, hX⟩ := hv
    obtain ⟨X', hX'⟩ := (hsurj u hu).choose_spec
    refine hLinj ?_
    show groupCohomology.H1π _ (L v) = groupCohomology.H1π _ (L _)
    rw [← sub_eq_zero, ← map_sub]
    refine (H1π_eq_zero_iff_cocycleValues _).2 ⟨X' - X, fun γ => ?_⟩
    rw [map_sub, Pi.sub_apply, hL, hL]
    have h := (hX γ).symm.trans (hX' γ)
    rw [map_sub]
    linear_combination (norm := abel) h

end Goldman
