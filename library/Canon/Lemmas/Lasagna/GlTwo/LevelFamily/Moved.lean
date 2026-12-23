/-
Level families moved by motions of space.
-/
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Comap
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Connected.PathConnected

/-!
# Moved families

A motion of open sets of space carries a family over `Q` to a family over `ℝ × Q`, whose level over
`(u, q)` is the level over `q` moved to the time `u`.  A pair of paths is transversal in it when
the second is so in the family.

## Main definitions and results

* `Lasagna.GlTwo.Motion`, `Motion.inv`: motions and their inverses.
* `LevelFamily.moved`, `LevelFamily.isTransversal_moved`;
* `LevelFamily.agreeAlong_moved_zero`: at the time `0` nothing has moved;
* `LevelFamily.isLevelLink_moved`, `LevelFamily.isPathCobordism_moved`: moved links and cobordisms.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo

/-- The determinant of a linear map of space. -/
def spaceDet (f : R3 →L[ℝ] R3) : ℝ :=
  planeDet (f (EuclideanSpace.single 0 1)) (f (EuclideanSpace.single 1 1))
    (f (EuclideanSpace.single 2 1))

theorem map_eq_combination (f : R3 →L[ℝ] R3) (v : R3) :
    f v = v 0 • f (EuclideanSpace.single 0 1) + v 1 • f (EuclideanSpace.single 1 1) +
      v 2 • f (EuclideanSpace.single 2 1) := by
  rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
  congr 1
  ext i
  fin_cases i <;> simp

/-- The determinant of three vectors moved by a linear map. -/
theorem planeDet_map (f : R3 →L[ℝ] R3) (v a b : R3) :
    planeDet (f v) (f a) (f b) = spaceDet f * planeDet v a b := by
  rw [map_eq_combination f v, map_eq_combination f a, map_eq_combination f b]
  simp only [spaceDet, planeDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The determinant of four vectors of space-time moved by a linear map of space. -/
theorem frameDet_map (f : R3 →L[ℝ] R3) (u w a b : R3 × ℝ) :
    frameDet (f u.1, u.2) (f w.1, w.2) (f a.1, a.2) (f b.1, b.2) =
      spaceDet f * frameDet u w a b := by
  simp only [map_eq_combination f u.1, map_eq_combination f w.1, map_eq_combination f a.1,
    map_eq_combination f b.1, spaceDet, planeDet, frameDet, minor, stCoord, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- An injective map of space has nonzero determinant. -/
theorem spaceDet_ne_zero {f : R3 →L[ℝ] R3} (hf : Function.Injective f) : spaceDet f ≠ 0 := by
  intro h
  obtain ⟨g, hg⟩ := LinearMap.injective_iff_surjective.1 hf |>.hasRightInverse
  have hm := planeDet_map f (g (EuclideanSpace.single 0 1)) (g (EuclideanSpace.single 1 1))
    (g (EuclideanSpace.single 2 1))
  have e : ∀ v, f (g v) = v := hg
  simp only [e, h, zero_mul] at hm
  simp [planeDet] at hm

/-- A motion of open sets of space: at every time a smooth injective immersion, smooth in the time
and the point together. -/
structure Motion where
  /-- The times and points. -/
  source : Set (ℝ × R3)
  /-- They form an open set. -/
  isOpen_source' : IsOpen source
  /-- The moved point. -/
  toFun : ℝ × R3 → R3
  /-- It is smooth. -/
  contDiffOn' : ContDiffOn ℝ ∞ toFun source
  /-- At every time it is injective. -/
  injOn' : ∀ u, InjOn (fun y => toFun (u, y)) {y | (u, y) ∈ source}
  /-- At every time it is an immersion. -/
  injective_fderiv' : ∀ p ∈ source, Function.Injective fun v : R3 => fderiv ℝ toFun p (0, v)

namespace Motion

variable (G : Motion)

/-- The differential in space. -/
def spaceDeriv (p : ℝ × R3) : R3 →L[ℝ] R3 :=
  (fderiv ℝ G.toFun p).comp (ContinuousLinearMap.inr ℝ ℝ R3)

theorem spaceDeriv_apply (p : ℝ × R3) (v : R3) :
    G.spaceDeriv p v = fderiv ℝ G.toFun p (0, v) := rfl

/-- The times and moved points. -/
def target : Set (ℝ × R3) := (fun p => (p.1, G.toFun p)) '' G.source

/-- The point that moves to the given one. -/
def inv (z : ℝ × R3) : R3 :=
  Function.invFunOn (fun y => G.toFun (z.1, y)) {y | (z.1, y) ∈ G.source} z.2

theorem mem_target {p : ℝ × R3} (hp : p ∈ G.source) : (p.1, G.toFun p) ∈ G.target :=
  ⟨p, hp, rfl⟩

theorem inv_apply {p : ℝ × R3} (hp : p ∈ G.source) : G.inv (p.1, G.toFun p) = p.2 :=
  (G.injOn' p.1).leftInvOn_invFunOn (show p.2 ∈ {y | (p.1, y) ∈ G.source} from hp)

theorem inv_spec {z : ℝ × R3} (hz : z ∈ G.target) :
    (z.1, G.inv z) ∈ G.source ∧ G.toFun (z.1, G.inv z) = z.2 := by
  obtain ⟨p, hp, rfl⟩ := hz
  rw [G.inv_apply hp]
  exact ⟨hp, rfl⟩

/-- Near each moved point the inverse is smooth, and the moved points are open. -/
theorem inv_local {z : ℝ × R3} (hz : z ∈ G.target) :
    G.target ∈ 𝓝 z ∧ ContDiffAt ℝ ∞ G.inv z := by
  obtain ⟨p, hp, rfl⟩ := hz
  set Ψ : ℝ × R3 → ℝ × R3 := fun q => (q.1, G.toFun q)
  have hΨ : ∀ q ∈ G.source, ContDiffAt ℝ ∞ Ψ q := fun q hq =>
    contDiffAt_fst.prodMk (G.contDiffOn'.contDiffAt (G.isOpen_source'.mem_nhds hq))
  have hd : ∀ q ∈ G.source, HasFDerivAt Ψ
      ((ContinuousLinearMap.fst ℝ ℝ R3).prod (fderiv ℝ G.toFun q)) q := fun q hq =>
    hasFDerivAt_fst.prodMk ((G.contDiffOn'.contDiffAt (G.isOpen_source'.mem_nhds hq)).differentiableAt
      (by simp)).hasFDerivAt
  have hinj : Function.Injective ((ContinuousLinearMap.fst ℝ ℝ R3).prod (fderiv ℝ G.toFun p)) := by
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨a, v⟩ h
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', Prod.mk_eq_zero] at h
    obtain ⟨rfl, h⟩ := h
    exact Prod.ext rfl ((injective_iff_map_eq_zero (G.spaceDeriv p)).1 (G.injective_fderiv' p hp) v h)
  set e : (ℝ × R3) ≃L[ℝ] ℝ × R3 := (LinearEquiv.ofBijective
    ((ContinuousLinearMap.fst ℝ ℝ R3).prod (fderiv ℝ G.toFun p)).toLinearMap
      ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩).toContinuousLinearEquiv
  have he : HasFDerivAt Ψ (e : ℝ × R3 →L[ℝ] ℝ × R3) p := hd p hp
  set Φ₀ := (hΨ p hp).toOpenPartialHomeomorph Ψ he (by simp)
  set Φ := Φ₀.restrOpen G.source G.isOpen_source'
  have hpΦ : p ∈ Φ.source := ⟨(hΨ p hp).mem_toOpenPartialHomeomorph_source he (by simp), hp⟩
  have hmem : (p.1, G.toFun p) ∈ Φ.target := Φ.map_source hpΦ
  have hsymm : Φ.symm (p.1, G.toFun p) = p := Φ.left_inv hpΦ
  have hsub : Φ.target ⊆ G.target := fun y hy =>
    ⟨Φ.symm y, (Φ.map_target hy).2, Φ.right_inv hy⟩
  refine ⟨mem_of_superset (Φ.open_target.mem_nhds hmem) hsub, ?_⟩
  have hs : ContDiffAt ℝ ∞ Φ.symm (p.1, G.toFun p) :=
    OpenPartialHomeomorph.contDiffAt_symm Φ (f₀' := e) hmem (by rw [hsymm]; exact he)
      (by rw [hsymm]; exact hΨ p hp)
  refine hs.snd.congr_of_eventuallyEq (eventually_of_mem (Φ.open_target.mem_nhds hmem) fun y hy => ?_)
  have hy' : Ψ (Φ.symm y) = y := Φ.right_inv hy
  conv_lhs => rw [← hy']
  exact G.inv_apply (Φ.map_target hy).2

theorem isOpen_target : IsOpen G.target :=
  isOpen_iff_mem_nhds.2 fun _ hz => (G.inv_local hz).1

theorem contDiffOn_inv : ContDiffOn ℝ ∞ G.inv G.target :=
  fun _ hz => (G.inv_local hz).2.contDiffWithinAt

/-- The inverse undoes the differential. -/
theorem fderiv_inv {p : ℝ × R3} (hp : p ∈ G.source) (a : ℝ) (w : R3) :
    fderiv ℝ G.inv (p.1, G.toFun p) (a, fderiv ℝ G.toFun p (a, w)) = w := by
  have hG := ((G.contDiffOn'.contDiffAt (G.isOpen_source'.mem_nhds hp)).differentiableAt
    (by simp)).hasFDerivAt
  have h := (((G.inv_local (G.mem_target hp)).2.differentiableAt (by simp)).hasFDerivAt.comp p
    (hasFDerivAt_fst.prodMk hG)).congr_of_eventuallyEq
    (eventually_of_mem (G.isOpen_source'.mem_nhds hp) fun q hq => (G.inv_apply hq).symm)
  exact DFunLike.congr_fun (h.unique hasFDerivAt_snd) (a, w)

/-- A motion that starts at rest keeps the orientation of space. -/
theorem spaceDet_pos {u : ℝ} {y : R3} (h0 : ∀ y', (0, y') ∈ G.source → G.toFun (0, y') = y')
    (hmem : ∀ u' ∈ uIcc 0 u, (u', y) ∈ G.source) : 0 < spaceDet (G.spaceDeriv (u, y)) := by
  set d : ℝ → ℝ := fun u' => spaceDet (G.spaceDeriv (u', y))
  have hcd : ContinuousOn (fderiv ℝ G.toFun) G.source :=
    G.contDiffOn'.continuousOn_fderiv_of_isOpen G.isOpen_source' (by simp)
  have hv : ∀ v : R3, ContinuousOn (fun u' : ℝ => fderiv ℝ G.toFun (u', y) (0, v)) (uIcc 0 u) :=
    fun v => ((hcd.comp (continuous_id.prodMk continuous_const).continuousOn hmem).clm_apply
      continuousOn_const)
  have hc : ContinuousOn d (uIcc 0 u) := by
    have hco : ∀ (v : R3) (j : Fin 3),
        ContinuousOn (fun u' : ℝ => fderiv ℝ G.toFun (u', y) (0, v) j) (uIcc 0 u) := fun v j =>
      (show Continuous fun x : R3 => x j by fun_prop).comp_continuousOn (hv v)
    simp only [d, spaceDet, planeDet, spaceDeriv_apply]
    fun_prop (disch := exact hco _ _)
  have hne : ∀ u' ∈ uIcc 0 u, d u' ≠ 0 := fun u' hu' =>
    spaceDet_ne_zero (G.injective_fderiv' _ (hmem u' hu'))
  have hd0 : d 0 = 1 := by
    have hev : (fun y' => G.toFun (0, y')) =ᶠ[𝓝 y] id :=
      eventually_of_mem ((G.isOpen_source'.preimage (continuous_const.prodMk continuous_id)).mem_nhds
        (hmem 0 left_mem_uIcc)) fun y' hy' => h0 y' hy'
    have hd : HasFDerivAt (fun y' => G.toFun (0, y')) (G.spaceDeriv (0, y)) y :=
      ((G.contDiffOn'.contDiffAt (G.isOpen_source'.mem_nhds (hmem 0 left_mem_uIcc))).differentiableAt
        (by simp)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right 0 y)
    simp [d, hd.unique ((hasFDerivAt_id y).congr_of_eventuallyEq hev), spaceDet, planeDet]
  rcases lt_or_gt_of_ne (hne u right_mem_uIcc) with h | h
  · obtain ⟨u', hu', h'⟩ := intermediate_value_uIcc hc
      (show (0 : ℝ) ∈ uIcc (d 0) (d u) from mem_uIcc.2 (Or.inr ⟨h.le, by rw [hd0]; norm_num⟩))
    exact absurd h' (hne u' hu')
  · exact h

end Motion

namespace LevelFamily

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The map that brings a moved point back. -/
def moveBack (G : Motion) (p : (ℝ × Q) × R3) : Q × R3 := (p.1.2, G.inv (p.1.1, p.2))

/-- The domain of `moveBack`. -/
def movedSet (G : Motion) : Set ((ℝ × Q) × R3) := {p | (p.1.1, p.2) ∈ G.target}

omit [NormedSpace ℝ Q] in
theorem isOpen_movedSet (G : Motion) : IsOpen (movedSet (Q := Q) G) :=
  G.isOpen_target.preimage
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd)

theorem contDiffOn_moveBack (G : Motion) :
    ContDiffOn ℝ ∞ (moveBack (Q := Q) G) (movedSet G) :=
  (contDiff_snd.comp contDiff_fst).contDiffOn.prodMk
    (G.contDiffOn_inv.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun _ hp => hp)

/-- The differential of `moveBack` on a moved vector. -/
theorem fderiv_moveBack (G : Motion) {u : ℝ} {y : R3} (hy : (u, y) ∈ G.source) (q : Q)
    (a : ℝ) (c : Q) (w : R3) :
    fderiv ℝ (moveBack G) ((u, q), G.toFun (u, y)) ((a, c), fderiv ℝ G.toFun (u, y) (a, w)) =
      (c, w) := by
  have hi := ((G.inv_local (G.mem_target hy)).2.differentiableAt (by simp)).hasFDerivAt
  have hA : HasFDerivAt (fun p : (ℝ × Q) × R3 => (p.1.1, p.2))
      (((ContinuousLinearMap.fst ℝ ℝ Q).comp (ContinuousLinearMap.fst ℝ (ℝ × Q) R3)).prod
        (ContinuousLinearMap.snd ℝ (ℝ × Q) R3)) ((u, q), G.toFun (u, y)) :=
    (((ContinuousLinearMap.fst ℝ ℝ Q).comp (ContinuousLinearMap.fst ℝ (ℝ × Q) R3)).prod
      (ContinuousLinearMap.snd ℝ (ℝ × Q) R3)).hasFDerivAt
  have h : HasFDerivAt (moveBack (Q := Q) G) _ ((u, q), G.toFun (u, y)) :=
    ((ContinuousLinearMap.snd ℝ ℝ Q).comp (ContinuousLinearMap.fst ℝ (ℝ × Q) R3)).hasFDerivAt.prodMk
      (hi.comp ((u, q), G.toFun (u, y)) (f := fun p : (ℝ × Q) × R3 => (p.1.1, p.2)) hA)
  rw [h.fderiv]
  exact Prod.ext rfl (G.fderiv_inv hy a w)

/-- The family `W` moved by `G` over the times `D`. -/
def moved (W : LevelFamily Q) (G : Motion) (D : Set ℝ) (hD : IsOpen D)
    (hA : ∀ u ∈ D, ∀ q ∈ W.dom, ∀ y, (q, y) ∈ W.carrier → (u, y) ∈ G.source) :
    LevelFamily (ℝ × Q) :=
  comap W (movedSet G) (isOpen_movedSet G) (moveBack G) (contDiffOn_moveBack G) (D ×ˢ W.dom)
    (hD.prod W.isOpen_dom') (fun _ _ h => h.2)
    (by
      rintro U g hg ⟨⟨u, q⟩, x⟩ hp hU hW y'
      obtain ⟨hs, hx⟩ := G.inv_spec hp
      obtain ⟨hUo, hgs, -, hsurj⟩ := W.isEquation' U g hg
      obtain ⟨⟨c, w⟩, hv⟩ := hsurj _ ⟨hU, hW⟩ y'
      refine ⟨((0, c), fderiv ℝ G.toFun (u, G.inv (u, x)) (0, w)), ?_⟩
      have h := fderiv_moveBack G hs q 0 c w
      rw [hx] at h
      rw [fderiv_comp _ ((hgs.contDiffAt (hUo.mem_nhds hU)).differentiableAt (by simp))
        (((contDiffOn_moveBack G).contDiffAt ((isOpen_movedSet G).mem_nhds hp)).differentiableAt
          (by simp)), ContinuousLinearMap.comp_apply, h]
      exact hv)
    (by
      intro K hK hKc
      set C : Set ((ℝ × Q) × R3) :=
        K ×ˢ (Prod.snd '' (W.carrier ∩ (Prod.snd '' K) ×ˢ univ)) ∩
          (fun p => (p.1.2, p.2)) ⁻¹' (W.carrier ∩ (Prod.snd '' K) ×ˢ univ)
      have hWK : IsCompact (W.carrier ∩ (Prod.snd '' K) ×ˢ univ) :=
        W.proper' _ (image_subset_iff.2 fun k hk => (hK hk).2) (hKc.image continuous_snd)
      have hC : IsCompact C := (hKc.prod (hWK.image continuous_snd)).inter_right
        (hWK.isClosed.preimage ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
      have hCs : ∀ p ∈ C, (p.1.1, p.2) ∈ G.source := fun p hp =>
        hA _ (hK hp.1.1).1 _ (hK hp.1.1).2 _ hp.2.1
      have hcont : ContinuousOn (fun p : (ℝ × Q) × R3 => (p.1, G.toFun (p.1.1, p.2))) C :=
        continuousOn_fst.prodMk (G.contDiffOn'.continuousOn.comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn hCs)
      convert hC.image_of_continuousOn hcont using 1
      ext ⟨⟨u, q⟩, x⟩
      constructor
      · rintro ⟨⟨hO, hW⟩, hk, -⟩
        obtain ⟨hs, hx⟩ := G.inv_spec hO
        have hm : (q, G.inv (u, x)) ∈ W.carrier ∩ (Prod.snd '' K) ×ˢ univ :=
          ⟨hW, ⟨_, hk, rfl⟩, trivial⟩
        exact ⟨((u, q), G.inv (u, x)), ⟨⟨hk, ⟨_, hm, rfl⟩⟩, hm⟩, Prod.ext rfl hx⟩
      · rintro ⟨⟨k, y⟩, hp, he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        refine ⟨⟨G.mem_target (hCs _ hp), ?_⟩, hp.1.1, trivial⟩
        show (q, G.inv (u, G.toFun (u, y))) ∈ W.carrier
        rw [G.inv_apply (hCs _ hp)]
        exact hp.2.1)

variable {W : LevelFamily Q} {G : Motion} {D : Set ℝ} {hD : IsOpen D}
  {hA : ∀ u ∈ D, ∀ q ∈ W.dom, ∀ y, (q, y) ∈ W.carrier → (u, y) ∈ G.source}

/-- The moved points of the family. -/
theorem mem_moved_iff {u : ℝ} {q : Q} {x : R3} (hu : u ∈ D) (hq : q ∈ W.dom) :
    ((u, q), x) ∈ (moved W G D hD hA).carrier ↔
      ∃ y, (q, y) ∈ W.carrier ∧ G.toFun (u, y) = x := by
  constructor
  · rintro ⟨hO, hW⟩
    exact ⟨_, hW, (G.inv_spec hO).2⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨G.mem_target (hA u hu q hq y hy), ?_⟩
    show (q, G.inv (u, G.toFun (u, y))) ∈ W.carrier
    rw [G.inv_apply (hA u hu q hq y hy)]
    exact hy

/-- The equations of the moved family in the moved point. -/
theorem fderiv_moved_eqn {U : Set (Q × R3)} {g : Q × R3 → ℝ × ℝ} (hg : W.IsEquation U g) {u : ℝ}
    {y : R3} {q : Q} (hy : (u, y) ∈ G.source) (hU : (q, y) ∈ U) (a : ℝ) (c : Q) (w : R3) :
    fderiv ℝ (g ∘ moveBack G) ((u, q), G.toFun (u, y)) ((a, c), fderiv ℝ G.toFun (u, y) (a, w)) =
      fderiv ℝ g (q, y) (c, w) := by
  obtain ⟨hUo, hgs, -, -⟩ := W.isEquation' U g hg
  have e : moveBack G ((u, q), G.toFun (u, y)) = (q, y) := Prod.ext rfl (G.inv_apply hy)
  rw [fderiv_comp _ (by rw [e]; exact (hgs.contDiffAt (hUo.mem_nhds hU)).differentiableAt (by simp))
    (((contDiffOn_moveBack G).contDiffAt ((isOpen_movedSet G).mem_nhds (G.mem_target hy))).differentiableAt
      (by simp)), ContinuousLinearMap.comp_apply, fderiv_moveBack G hy, e]

/-- **A moving time along a transversal path gives a transversal path.** -/
theorem isTransversal_moved {r : ℝ → ℝ} {T : ℝ → Q} (hT : W.IsTransversal T)
    (hr : ContDiff ℝ ∞ r) (hrest : ∃ ε > 0, (∀ t < ε, r t = r 0) ∧ ∀ t > 1 - ε, r t = r 1)
    (hrD : ∀ t, r t ∈ D) : (moved W G D hD hA).IsTransversal fun t => (r t, T t) := by
  obtain ⟨hTs, ⟨ε, hε, hb, ht⟩, hdom, hsurj⟩ := hT
  obtain ⟨ε', hε', hb', ht'⟩ := hrest
  refine ⟨hr.prodMk hTs, ⟨min ε ε', lt_min hε hε', fun t h => ?_, fun t h => ?_⟩,
    fun t => ⟨hrD t, hdom t⟩, ?_⟩
  · simp only [hb t (h.trans_le (min_le_left _ _)), hb' t (h.trans_le (min_le_right _ _))]
  · simp only [ht t ((sub_le_sub (by norm_num) (min_le_left ε ε')).trans_lt h), ht' t
      ((sub_le_sub (by norm_num) (min_le_right ε ε')).trans_lt h)]
  rintro _ _ ⟨U, g, hg, rfl, rfl⟩ ⟨x, t⟩ ⟨⟨hO, hU⟩, -, hW⟩ y'
  obtain ⟨hs, hx'⟩ := G.inv_spec (z := (r t, x)) hO
  set y := G.inv (r t, x)
  have hx : G.toFun (r t, y) = x := hx'
  obtain ⟨⟨v, b⟩, hvb⟩ := hsurj U g hg (y, t) ⟨hU, hW⟩ y'
  rw [fderiv_comp_pathPoint hTs hg (z := (y, t)) hU] at hvb
  refine ⟨(fderiv ℝ G.toFun (r t, y) (b * deriv r t, v), b), ?_⟩
  rw [fderiv_comp_pathPoint (hr.prodMk hTs) (W := moved W G D hD hA)
    ⟨U, g, hg, rfl, rfl⟩ (z := (x, t)) ⟨hO, hU⟩]
  have hd : deriv (fun s => (r s, T s)) t = (deriv r t, deriv T t) :=
    (((hr.differentiable (by simp) t).hasDerivAt).prodMk
      (hTs.differentiable (by simp) t).hasDerivAt).deriv
  show fderiv ℝ (g ∘ moveBack G) ((r t, T t), x)
    (b • deriv (fun s => (r s, T s)) t, _) = y'
  rw [hd, ← hx, Prod.smul_mk, smul_eq_mul]
  exact (fderiv_moved_eqn hg hs hU (b * deriv r t) (b • deriv T t) v).trans hvb

/-- At a time at which the motion rests at the identity the moved family agrees with the family. -/
theorem agreeAlong_moved_zero (h0 : ∀ y, (0, y) ∈ G.source → G.toFun (0, y) = y)
    (h0D : (0 : ℝ) ∈ D) {T : ℝ → Q} (hTs : ContDiff ℝ ∞ T) (hTd : ∀ t, T t ∈ W.dom) :
    AgreeAlong W T (moved W G D hD hA) fun t => (0, T t) := by
  refine agreeAlong_comap hTs (contDiff_const.prodMk hTs) (fun z hz => ?_) fun z hz => ?_
  · have hs := hA 0 h0D _ (hTd z.2) z.1 hz
    have h := G.mem_target hs
    rwa [h0 _ hs] at h
  · obtain ⟨hs, hx⟩ := G.inv_spec (z := (0, z.1)) hz
    exact Prod.ext rfl ((h0 _ hs).symm.trans hx)

/-- A moved level link is a level link. -/
theorem isLevelLink_moved {u : ℝ} {q : Q} {L L' : SpaceLink} (hu : u ∈ D) (hq : q ∈ W.dom)
    (hL : W.IsLevelLink q L)
    (hcar : L'.2.carrier = (fun y => G.toFun (u, y)) '' L.2.carrier)
    (hdir : ∀ i s, ∃ j s', ∃ k : ℝ, 0 < k ∧ L'.2 i s = G.toFun (u, L.2 j s') ∧
      deriv (L'.2 i) s = k • G.spaceDeriv (u, L.2 j s') (deriv (L.2 j) s'))
    (hdet : ∀ y ∈ L.2.carrier, 0 < spaceDet (G.spaceDeriv (u, y))) :
    (moved W G D hD hA).IsLevelLink (u, q) L' := by
  refine ⟨?_, ?_⟩
  · ext x
    rw [hcar, hL.1]
    exact (mem_moved_iff (hD := hD) (hA := hA) hu hq).symm
  rintro _ _ ⟨U, g, hg, rfl, rfl⟩ i s ⟨hO, hU⟩ a b ha hb
  obtain ⟨j, s', k, hk, hp, hv⟩ := hdir i s
  set y := L.2 j s'
  have hy : (u, y) ∈ G.source :=
    hA u hu q hq y ((Set.ext_iff.1 hL.1 y).1 (mem_iUnion.2 ⟨j, s', rfl⟩))
  have hyU : (q, y) ∈ U := by
    have : moveBack G ((u, q), L'.2 i s) ∈ U := hU
    rwa [hp, show moveBack G ((u, q), G.toFun (u, y)) = (q, y) from
      Prod.ext rfl (G.inv_apply hy)] at this
  set f := G.spaceDeriv (u, y)
  obtain ⟨e, he⟩ := ((LinearMap.injective_iff_surjective (f := f.toLinearMap)).1
    (G.injective_fderiv' (u, y) hy)).hasRightInverse
  have hrule : ∀ v : R3, fderiv ℝ g (q, y) (0, v) =
      fderiv ℝ (g ∘ moveBack G) ((u, q), L'.2 i s) (0, f v) := fun v => by
    rw [hp]
    exact (fderiv_moved_eqn hg hy hyU 0 0 v).symm
  have hfe : ∀ v, f (e v) = v := he
  have hpos := hL.2 U g hg j s' hyU (e a) (e b) (by rw [hrule, hfe]; exact ha)
    (by rw [hrule, hfe]; exact hb)
  have hm : planeDet (f (deriv (L.2 j) s')) a b =
      spaceDet f * planeDet (deriv (L.2 j) s') (e a) (e b) := by
    have := planeDet_map f (deriv (L.2 j) s') (e a) (e b)
    simpa only [hfe] using this
  have hk' : ∀ v : R3, planeDet (k • v) a b = k * planeDet v a b := fun v => by
    simp [planeDet]; ring
  rw [hv, hk', hm]
  exact mul_pos hk (mul_pos (hdet y (mem_iUnion.2 ⟨j, s', rfl⟩)) hpos)

/-- The image of a path cobordism at one time of the motion is the moved path cobordism. -/
theorem isPathCobordism_moved {u : ℝ} {T : ℝ → Q} {L M L' M' : SpaceLink}
    {S : Knot.LinkCobordism L.2 M.2} {S' : Knot.LinkCobordism L'.2 M'.2} (hu : u ∈ D)
    (hT : W.IsTransversal T) (hS : W.IsPathCobordism T S)
    (hcar : S'.carrier = (fun p => (G.toFun (u, p.1), p.2)) '' S.carrier)
    (hch : ∀ V φ, Knot.IsPositiveChart S.carrier S.coframe V φ →
      Knot.IsPositiveChart S'.carrier S'.coframe V fun r => (G.toFun (u, (φ r).1), (φ r).2))
    (hdet : ∀ p ∈ S.carrier, 0 < spaceDet (G.spaceDeriv (u, p.1))) :
    (moved W G D hD hA).IsPathCobordism (fun t => (u, T t)) S' := by
  refine ⟨?_, fun V ψ hψ r hr => ?_⟩
  · ext ⟨x, t⟩
    rw [hcar, hS.1]
    constructor
    · rintro ⟨⟨y, t'⟩, hy, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact (mem_moved_iff (hD := hD) (hA := hA) hu (hT.2.2.1 t')).2 ⟨y, hy, rfl⟩
    · intro h
      obtain ⟨y, hy, rfl⟩ := (mem_moved_iff (hD := hD) (hA := hA) hu (hT.2.2.1 t)).1 h
      exact ⟨(y, t), hy, rfl⟩
  rintro _ _ ⟨U, g, hg, rfl, rfl⟩ ⟨hO, hU⟩ a b ha hb
  obtain ⟨⟨y, t⟩, hy, he⟩ : ψ r ∈ (fun p => (G.toFun (u, p.1), p.2)) '' S.carrier :=
    hcar ▸ hψ.mapsTo hr
  obtain ⟨Vφ, φ, hφ, q, hq, hqe⟩ := S.exists_chart' _ hy
  have hs : (u, y) ∈ G.source := hA u hu _ (hT.2.2.1 t) y ((Set.ext_iff.1 hS.1 (y, t)).1 hy)
  obtain ⟨x₁, y₁, z₁, w₁, hdet', e1, e2⟩ :=
    hψ.exists_fderiv_eq (hch Vφ φ hφ) hr hq (by rw [hqe]; exact he.symm)
  rw [e1, e2, frameDet_change_left]
  refine mul_pos (by linarith) ?_
  set f := G.spaceDeriv (u, y)
  have hJ : HasFDerivAt (fun p : R3 × ℝ => (G.toFun (u, p.1), p.2))
      ((f.comp (ContinuousLinearMap.fst ℝ R3 ℝ)).prod (ContinuousLinearMap.snd ℝ R3 ℝ)) (φ q) := by
    rw [hqe]
    have h1 : HasFDerivAt (fun y' => G.toFun (u, y')) f y :=
      ((G.contDiffOn'.contDiffAt (G.isOpen_source'.mem_nhds hs)).differentiableAt
        (by simp)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right u y)
    exact (h1.comp (y, t) (f := fun p : R3 × ℝ => p.1) hasFDerivAt_fst).prodMk
      (hasFDerivAt_snd (p := (y, t)))
  have hd : ∀ v, fderiv ℝ (fun r' => (G.toFun (u, (φ r').1), (φ r').2)) q v =
      (f (fderiv ℝ φ q v).1, (fderiv ℝ φ q v).2) := fun v => by
    show fderiv ℝ ((fun p : R3 × ℝ => (G.toFun (u, p.1), p.2)) ∘ φ) q v = _
    rw [(hJ.comp q (hφ.differentiableAt hq).hasFDerivAt).fderiv]
    rfl
  rw [hd, hd]
  obtain ⟨e, hinv⟩ := ((LinearMap.injective_iff_surjective (f := f.toLinearMap)).1
    (G.injective_fderiv' (u, y) hs)).hasRightInverse
  have hyU : pathPoint T (φ q) ∈ U := by
    rw [hqe]
    have h := hU
    rw [← he] at h
    simpa [pathPoint, moveBack, G.inv_apply hs] using h
  have hrule : ∀ n : R3 × ℝ, fderiv ℝ (g ∘ pathPoint T) (φ q) (e n.1, n.2) =
      fderiv ℝ ((g ∘ moveBack G) ∘ pathPoint fun t' => (u, T t')) (ψ r) n := fun n => by
    rw [fderiv_comp_pathPoint hT.1 hg hyU,
      fderiv_comp_pathPoint (W := moved W G D hD hA) (contDiff_const.prodMk hT.1)
        ⟨U, g, hg, rfl, rfl⟩ ⟨hO, hU⟩]
    have hder : deriv (fun t' => (u, T t')) t = (0, deriv T t) :=
      ((hasDerivAt_const t u).prodMk (hT.1.differentiable (by simp) t).hasDerivAt).deriv
    have hg' := fderiv_moved_eqn (G := G) hg (u := u) (y := y) (q := T t) hs
      (by simpa [pathPoint, hqe] using hyU) 0 (n.2 • deriv T t) (e n.1)
    rw [hqe, ← he]
    simp only [pathPoint]
    rw [hder, Prod.smul_mk, smul_zero, ← hg', show fderiv ℝ G.toFun (u, y) (0, e n.1) = n.1 from
      hinv n.1]
  have hpos := hS.2 Vφ φ hφ q hq U g hg hyU (e a.1, a.2) (e b.1, b.2)
    ((hrule a).trans ha) ((hrule b).trans hb)
  have hm := frameDet_map f (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)) (e a.1, a.2) (e b.1, b.2)
  rw [show f (e a.1, a.2).1 = a.1 from hinv a.1, show f (e b.1, b.2).1 = b.1 from hinv b.1] at hm
  rw [hm]
  exact mul_pos (hdet _ hy) hpos

end LevelFamily

end Lasagna.GlTwo

end
