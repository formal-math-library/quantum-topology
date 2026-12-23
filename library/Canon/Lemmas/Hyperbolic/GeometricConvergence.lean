/-
Geometric convergence of complete hyperbolic manifolds: convergence of the groups gives
convergence of the manifolds, and limits of manifolds with growing injectivity radius.
-/
import Canon.Hyperbolic.GeometricLimit
import Canon.Lemmas.Hyperbolic.GeodesicUnique
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Canon.Lemmas.Hyperbolic.IsometryConvergence
import Canon.Lemmas.Hyperbolic.ManifoldDistance
import Canon.Lemmas.Hyperbolic.QuasiIsometry

/-!
# Geometric convergence of manifolds and of their groups

* `Hyperbolic.CompleteStructure.convergesGeometrically_of_isGeometricLimit`: if the groups of
  complete hyperbolic manifolds, conjugated so that one point `p` of `H³` lies over all base
  points, converge geometrically to the group of a complete hyperbolic manifold, then the
  manifolds converge geometrically, in the quasi-isometric topology, to this manifold with the
  image of `p` as base point.
* `Hyperbolic.CompleteStructure.Γ_eq_bot_of_convergesGeometrically_of_forall_lt`: if the
  injectivity radius at the base points of a sequence of complete hyperbolic manifolds tends to
  infinity, then the group of every geometric limit of the sequence is trivial.
-/

universe u v

namespace Hyperbolic

namespace CompleteStructure

open Filter Topology Metric UpperHalfSpace

section Conjugate

variable {X : Type u} [TopologicalSpace X] (S : CompleteStructure X)
  (g : UpperHalfSpace ≃ᵢ UpperHalfSpace)

/-- The distance from `u` to the image of `v` under a conjugate `g γ g⁻¹`. -/
theorem dist_conj_apply (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (u v : UpperHalfSpace) :
    dist u ((g * γ * g⁻¹) v) = dist (g⁻¹ u) (γ (g⁻¹ v)) := by
  calc dist u ((g * γ * g⁻¹) v) = dist (g (g⁻¹ u)) (g (γ (g⁻¹ v))) := by
        rw [IsometryEquiv.apply_inv_self]
        rfl
    _ = dist (g⁻¹ u) (γ (g⁻¹ v)) := g.dist_eq _ _

/-- In the identification of `H³` that is changed by the isometry `g`, the distance of the images
of `u` and `v` in the manifold is at most the distance from `u` to the image of `v` under an
element of the conjugated group. -/
theorem manifoldDist_proj_inv_le_of_mem_map {δ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hδ : δ ∈ S.Γ.map (MulAut.conj g).toMonoidHom) (u v : UpperHalfSpace) :
    S.manifoldDist (S.proj (g⁻¹ u)) (S.proj (g⁻¹ v)) ≤ dist u (δ v) := by
  obtain ⟨γ, hγ, rfl⟩ := hδ
  change _ ≤ dist u ((g * γ * g⁻¹) v)
  rw [dist_conj_apply]
  exact S.manifoldDist_proj_proj_le_of_mem hγ _ _

/-- In the identification of `H³` that is changed by the isometry `g`, the distance of the images
of `u` and `v` in the manifold is the distance from `u` to the image of `v` under some element of
the conjugated group. -/
theorem exists_mem_map_manifoldDist_eq (u v : UpperHalfSpace) :
    ∃ δ ∈ S.Γ.map (MulAut.conj g).toMonoidHom,
      S.manifoldDist (S.proj (g⁻¹ u)) (S.proj (g⁻¹ v)) = dist u (δ v) := by
  obtain ⟨γ, hγ, hd⟩ := S.exists_mem_manifoldDist_eq (g⁻¹ u) (g⁻¹ v)
  refine ⟨g * γ * g⁻¹, ⟨γ, hγ, rfl⟩, ?_⟩
  rw [dist_conj_apply, hd]

/-- In the identification of `H³` that is changed by the isometry `g`, every point `a` of the
manifold has a point `u` over it whose distance from `p` is the distance in the manifold from the
image of `p` to `a`. -/
theorem exists_proj_inv_eq_dist_eq (p : UpperHalfSpace) (a : X) :
    ∃ u, S.proj (g⁻¹ u) = a ∧ dist p u = S.manifoldDist (S.proj (g⁻¹ p)) a := by
  obtain ⟨q, hq, hd⟩ := S.exists_proj_eq_dist_eq (g⁻¹ p) a
  refine ⟨g q, ?_, ?_⟩
  · rw [IsometryEquiv.inv_apply_self, hq]
  · rw [← hd, ← g.dist_eq (g⁻¹ p) q, IsometryEquiv.apply_inv_self]

variable {Y : Type v} [TopologicalSpace Y] (T : CompleteStructure Y)

/-- Groups that are close on a ball give close distances: let `S` and `T` be complete hyperbolic
structures and `g` an isometry of `H³`. Suppose that every element of the group of `T` that moves
`p` by at most `4 r` is within `c` of an element of the group of `S` conjugated by `g`, at all
points of the closed ball of radius `r` about `p`, and conversely. Then for `u`, `v` in this
ball, the distance of their images in the manifold of `T` and the distance of the images of
`g⁻¹ u`, `g⁻¹ v` in the manifold of `S` differ by at most `c`. -/
theorem abs_manifoldDist_sub_le_of_near (p : UpperHalfSpace) {r c : ℝ}
    (h1 : ∀ γ ∈ T.Γ, dist p (γ p) ≤ 4 * r → ∃ δ ∈ S.Γ.map (MulAut.conj g).toMonoidHom,
      ∀ q ∈ closedBall p r, dist (δ q) (γ q) ≤ c)
    (h2 : ∀ δ ∈ S.Γ.map (MulAut.conj g).toMonoidHom, dist p (δ p) ≤ 4 * r → ∃ γ ∈ T.Γ,
      ∀ q ∈ closedBall p r, dist (δ q) (γ q) ≤ c)
    {u v : UpperHalfSpace} (hu : dist p u ≤ r) (hv : dist p v ≤ r) :
    |T.manifoldDist (T.proj u) (T.proj v) -
      S.manifoldDist (S.proj (g⁻¹ u)) (S.proj (g⁻¹ v))| ≤ c := by
  have huv : dist u v ≤ 2 * r := by
    have := dist_triangle u p v
    rw [dist_comm u p] at this
    linarith
  have hvmem : v ∈ closedBall p r := by rwa [mem_closedBall, dist_comm]
  have hmove : ∀ η : UpperHalfSpace ≃ᵢ UpperHalfSpace, dist u (η v) ≤ dist u v →
      dist p (η p) ≤ 4 * r := by
    intro η hη
    have h4 := dist_triangle4 p u (η v) (η p)
    rw [η.dist_eq, dist_comm v p] at h4
    linarith
  rw [abs_le]
  constructor
  · obtain ⟨γ, hγ, hd⟩ := T.exists_mem_manifoldDist_eq u v
    have hle : dist u (γ v) ≤ dist u v := hd ▸ T.manifoldDist_proj_le u v
    obtain ⟨δ, hδ, hnear⟩ := h1 γ hγ (hmove γ hle)
    have h3 := S.manifoldDist_proj_inv_le_of_mem_map g hδ u v
    have h4 := dist_triangle u (γ v) (δ v)
    have h5 := hnear v hvmem
    rw [dist_comm] at h5
    linarith
  · obtain ⟨δ, hδ, hd⟩ := S.exists_mem_map_manifoldDist_eq g u v
    have hle : dist u (δ v) ≤ dist u v := by
      rw [← hd]
      have := S.manifoldDist_proj_inv_le_of_mem_map g (Subgroup.one_mem _) u v
      exact this
    obtain ⟨γ, hγ, hnear⟩ := h2 δ hδ (hmove δ hle)
    have h3 := T.manifoldDist_proj_proj_le_of_mem hγ u v
    have h4 := dist_triangle u (δ v) (γ v)
    have h5 := hnear v hvmem
    linarith

end Conjugate

/-- **Convergence of the groups gives convergence of the manifolds.** Let `X n` be complete
hyperbolic manifolds with structures `S n` and base points `x n`, and `Y` one with structure `T`
and base point `y`. Suppose that there are isometries `g n` of `H³` and a point `p` over `y` such
that `(g n)⁻¹ p` lies over `x n` and the conjugated groups `g n Γₙ (g n)⁻¹` converge
geometrically to the group of `T`. Then the manifolds `X n` with the base points `x n` converge
geometrically to `Y` with the base point `y`. -/
theorem convergesGeometrically_of_isGeometricLimit {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)]
    {Y : Type v} [TopologicalSpace Y] {S : ∀ n, CompleteStructure (X n)} {x : ∀ n, X n}
    {T : CompleteStructure Y} {y : Y} (g : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (p : UpperHalfSpace) (hy : T.proj p = y) (hx : ∀ n, (S n).proj ((g n)⁻¹ p) = x n)
    (h : IsGeometricLimit (fun n => (S n).Γ.map (MulAut.conj (g n)).toMonoidHom) T.Γ) :
    ConvergesGeometrically S x T y := by
  intro ε hε r hr
  have hc : 0 < ε / 22 := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_forall_mem_exists_near_of_tendsto
    (Γ := fun n => (S n).Γ.map (MulAut.conj (g n)).toMonoidHom) (Λ := T.Γ) h.1
    T.properlyDiscontinuous p r (4 * r) hc
  obtain ⟨N₂, hN₂⟩ := exists_forall_mem_exists_near_of_subseq
    (Γ := fun n => (S n).Γ.map (MulAut.conj (g n)).toMonoidHom) (Λ := T.Γ) h.2 p r (4 * r) hc
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn.le
  have hn2 : N₂ ≤ n := (le_max_right _ _).trans hn.le
  have hn0 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by omega)
  subst hy
  have hxn := hx n
  have key : ∀ u v, dist p u ≤ r → dist p v ≤ r →
      |T.manifoldDist (T.proj u) (T.proj v) -
        (S n).manifoldDist ((S n).proj ((g n)⁻¹ u)) ((S n).proj ((g n)⁻¹ v))| ≤ ε / 22 :=
    fun u v hu hv => abs_manifoldDist_sub_le_of_near (S n) (g n) T p (hN₁ n hn1) (hN₂ n hn2) hu hv
  let := (S n).pseudoMetricSpace
  let := T.pseudoMetricSpace
  have liftS : ∀ a : Metric.closedBall (x n) r,
      ∃ u, (S n).proj ((g n)⁻¹ u) = a.1 ∧ dist p u ≤ r := by
    intro a
    obtain ⟨u, hu, hd⟩ := (S n).exists_proj_inv_eq_dist_eq (g n) p a.1
    refine ⟨u, hu, ?_⟩
    have ha : (S n).manifoldDist a.1 (x n) ≤ r := a.2
    rw [hd, hxn]
    exact ((S n).pseudoMetricSpace.dist_comm _ _).trans_le ha
  have liftT : ∀ b : Metric.closedBall (T.proj p) r, ∃ v, T.proj v = b.1 ∧ dist p v ≤ r := by
    intro b
    obtain ⟨v, hv, hd⟩ := T.exists_proj_eq_dist_eq p b.1
    refine ⟨v, hv, ?_⟩
    have hb : T.manifoldDist b.1 (T.proj p) ≤ r := b.2
    rw [hd]
    exact (T.pseudoMetricSpace.dist_comm _ _).trans_le hb
  choose ℓS hℓS1 hℓS2 using liftS
  choose ℓT hℓT1 hℓT2 using liftT
  have hFmem : ∀ a, T.proj (ℓS a) ∈ Metric.closedBall (T.proj p) r := fun a =>
    (T.manifoldDist_proj_le _ _).trans (by rw [dist_comm]; exact hℓS2 a)
  have hGmem : ∀ b, (S n).proj ((g n)⁻¹ (ℓT b)) ∈ Metric.closedBall (x n) r := by
    intro b
    change (S n).manifoldDist ((S n).proj ((g n)⁻¹ (ℓT b))) (x n) ≤ r
    rw [← hxn]
    refine ((S n).manifoldDist_proj_inv_le_of_mem_map (g n) (Subgroup.one_mem _) _ _).trans ?_
    change dist (ℓT b) p ≤ r
    rw [dist_comm]
    exact hℓT2 b
  have hK1 : (1 : ℝ) ≤ 1 + 1 / (n : ℝ) := by
    have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    linarith
  have hK2 : (1 : ℝ) + 1 / (n : ℝ) ≤ 2 := by
    have : 1 / (n : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hn0
    linarith
  have hKinv : (1 + 1 / (n : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK1
  have hKinv0 : 0 ≤ (1 + 1 / (n : ℝ))⁻¹ := inv_nonneg.2 (by linarith)
  obtain ⟨f, hf⟩ := exists_isQuasiIsometry_closedBall_of_maps (X := X n) (Y := Y) (x := x n)
    (y := T.proj p) (r := r) (K := 1 + 1 / (n : ℝ)) (c := ε / 22)
    (F := fun a => ⟨T.proj (ℓS a), hFmem a⟩)
    (G := fun b => ⟨(S n).proj ((g n)⁻¹ (ℓT b)), hGmem b⟩) hK1 hK2 hc
    (fun a a' => by
      have hk := key (ℓS a) (ℓS a') (hℓS2 a) (hℓS2 a')
      rw [hℓS1, hℓS1, abs_le] at hk
      have hd : 0 ≤ (S n).manifoldDist a.1 a'.1 := (S n).manifoldDist_nonneg _ _
      change (1 + 1 / (n : ℝ))⁻¹ * (S n).manifoldDist a.1 a'.1 - ε / 22 ≤
          T.manifoldDist (T.proj (ℓS a)) (T.proj (ℓS a')) ∧
        T.manifoldDist (T.proj (ℓS a)) (T.proj (ℓS a')) ≤
          (1 + 1 / (n : ℝ)) * (S n).manifoldDist a.1 a'.1 + ε / 22
      constructor
      · nlinarith [hk.1]
      · nlinarith [hk.2])
    (fun b => by
      change T.manifoldDist (T.proj (ℓS ⟨(S n).proj ((g n)⁻¹ (ℓT b)), hGmem b⟩)) b.1 ≤ ε / 22
      have hk := key (ℓS ⟨(S n).proj ((g n)⁻¹ (ℓT b)), hGmem b⟩) (ℓT b) (hℓS2 _) (hℓT2 b)
      rw [hℓS1, hℓT1, abs_le] at hk
      have h0 : (S n).manifoldDist ((S n).proj ((g n)⁻¹ (ℓT b)))
          ((S n).proj ((g n)⁻¹ (ℓT b))) = 0 := (S n).manifoldDist_eq_zero.2 rfl
      linarith [hk.2])
    (S n).mk_le_continuum T.mk_le_continuum
    (fun a ha => (S n).continuum_le_mk_setOf hr hc ha)
    (fun b hb => T.continuum_le_mk_setOf hr hc hb)
  have e : 22 * (ε / 22) = ε := by ring
  rw [e] at hf
  exact ⟨f, hf⟩

/-- Four points in the limit: in a proper metric space, suppose that for every `k` there are
constants `1 ≤ K ≤ 1 + 1 / (k + 1)` and `0 ≤ η ≤ 1 / (k + 1)` and points `a`, `b`, `c₁`, `c₂`
within `L` of `o` with `L / 2 ≤ K d(a, b) + η`, with `K⁻¹ d - η ≤ L / 4` for the distances `d`
from `c₁` and `c₂` to `a` and to `b`, and with `s₀ ≤ K d(c₁, c₂) + η`. Then there are points
with `L / 2 ≤ d(a, b)`, with distances at most `L / 4` from `c₁` and `c₂` to `a` and to `b`, and
with `s₀ ≤ d(c₁, c₂)`. -/
theorem _root_.Hyperbolic.exists_four_points_of_forall {α : Type*} [PseudoMetricSpace α]
    [ProperSpace α] {L s₀ : ℝ} (o : α)
    (h : ∀ k : ℕ, ∃ (K η : ℝ) (a b c₁ c₂ : α), 1 ≤ K ∧ K ≤ 1 + 1 / ((k : ℝ) + 1) ∧ 0 ≤ η ∧
      η ≤ 1 / ((k : ℝ) + 1) ∧ dist o a ≤ L ∧ dist o b ≤ L ∧ dist o c₁ ≤ L ∧ dist o c₂ ≤ L ∧
      L / 2 ≤ K * dist a b + η ∧ K⁻¹ * dist a c₁ - η ≤ L / 4 ∧ K⁻¹ * dist c₁ b - η ≤ L / 4 ∧
      K⁻¹ * dist a c₂ - η ≤ L / 4 ∧ K⁻¹ * dist c₂ b - η ≤ L / 4 ∧ s₀ ≤ K * dist c₁ c₂ + η) :
    ∃ a b c₁ c₂ : α, L / 2 ≤ dist a b ∧ dist a c₁ ≤ L / 4 ∧ dist c₁ b ≤ L / 4 ∧
      dist a c₂ ≤ L / 4 ∧ dist c₂ b ≤ L / 4 ∧ s₀ ≤ dist c₁ c₂ := by
  choose K η a b c₁ c₂ hK1 hK2 hη0 hη1 ha hb hc₁ hc₂ e1 e2 e3 e4 e5 e6 using h
  have hcomp : IsCompact ((closedBall o L ×ˢ closedBall o L) ×ˢ
      (closedBall o L ×ˢ closedBall o L) : Set ((α × α) × (α × α))) :=
    ((isCompact_closedBall o L).prod (isCompact_closedBall o L)).prod
      ((isCompact_closedBall o L).prod (isCompact_closedBall o L))
  have hmem : ∀ k, ((a k, b k), (c₁ k, c₂ k)) ∈ ((closedBall o L ×ˢ closedBall o L) ×ˢ
      (closedBall o L ×ˢ closedBall o L) : Set ((α × α) × (α × α))) := fun k =>
    ⟨⟨by rw [mem_closedBall, dist_comm]; exact ha k, by rw [mem_closedBall, dist_comm]; exact hb k⟩,
      ⟨by rw [mem_closedBall, dist_comm]; exact hc₁ k,
        by rw [mem_closedBall, dist_comm]; exact hc₂ k⟩⟩
  obtain ⟨⟨⟨a', b'⟩, ⟨c₁', c₂'⟩⟩, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hmem
  have hfst := (continuous_fst.tendsto _).comp hlim
  have hsnd := (continuous_snd.tendsto _).comp hlim
  have hta : Tendsto (fun k => a (φ k)) atTop (𝓝 a') := (continuous_fst.tendsto _).comp hfst
  have htb : Tendsto (fun k => b (φ k)) atTop (𝓝 b') := (continuous_snd.tendsto _).comp hfst
  have htc₁ : Tendsto (fun k => c₁ (φ k)) atTop (𝓝 c₁') := (continuous_fst.tendsto _).comp hsnd
  have htc₂ : Tendsto (fun k => c₂ (φ k)) atTop (𝓝 c₂') := (continuous_snd.tendsto _).comp hsnd
  have hzero : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hφle : ∀ k : ℕ, 1 / ((φ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    have hk : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ.id_le k
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have htη : Tendsto (fun k => η (φ k)) atTop (𝓝 0) :=
    squeeze_zero (fun k => hη0 (φ k)) (fun k => (hη1 (φ k)).trans (hφle k)) hzero
  have htK : Tendsto (fun k => K (φ k)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ => 1 + 1 / ((k : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hzero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun k => hK1 (φ k)) fun k => (hK2 (φ k)).trans (by linarith [hφle k])
  have htKinv : Tendsto (fun k => (K (φ k))⁻¹) atTop (𝓝 1) := by
    simpa using htK.inv₀ one_ne_zero
  have lower : ∀ {u v : ℕ → α} {u' v' : α} {t : ℝ}, Tendsto (fun k => u (φ k)) atTop (𝓝 u') →
      Tendsto (fun k => v (φ k)) atTop (𝓝 v') → (∀ k, t ≤ K k * dist (u k) (v k) + η k) →
      t ≤ dist u' v' := by
    intro u v u' v' t hu hv hle
    have hlim' : Tendsto (fun k => K (φ k) * dist (u (φ k)) (v (φ k)) + η (φ k)) atTop
        (𝓝 (1 * dist u' v' + 0)) := (htK.mul (hu.dist hv)).add htη
    rw [one_mul, add_zero] at hlim'
    exact ge_of_tendsto' hlim' fun k => hle (φ k)
  have upper : ∀ {u v : ℕ → α} {u' v' : α} {t : ℝ}, Tendsto (fun k => u (φ k)) atTop (𝓝 u') →
      Tendsto (fun k => v (φ k)) atTop (𝓝 v') → (∀ k, (K k)⁻¹ * dist (u k) (v k) - η k ≤ t) →
      dist u' v' ≤ t := by
    intro u v u' v' t hu hv hle
    have hlim' : Tendsto (fun k => (K (φ k))⁻¹ * dist (u (φ k)) (v (φ k)) - η (φ k)) atTop
        (𝓝 (1 * dist u' v' - 0)) := (htKinv.mul (hu.dist hv)).sub htη
    rw [one_mul, sub_zero] at hlim'
    exact le_of_tendsto' hlim' fun k => hle (φ k)
  exact ⟨a', b', c₁', c₂', lower hta htb e1, upper hta htc₁ e2, upper htc₁ htb e3,
    upper hta htc₂ e4, upper htc₂ htb e5, lower htc₁ htc₂ e6⟩

/-- Two midpoints on a shortest geodesic loop: if the group of the complete hyperbolic structure
`T` is not trivial, then for every point `p` of `H³` there are `L > 0` and points `m`, `m₁`,
`m₂` of `H³` such that in the manifold the image of `m` has distance `L / 2` from the image of
`p`, the images of `m₁` and of `m₂` have distance at most `L / 4` from the images of `p` and of
`m`, and the images of `m₁` and `m₂` are distinct. All these images lie within `L / 2` of the
image of `p`. -/
theorem exists_two_midpoints {Y : Type v} [TopologicalSpace Y] (T : CompleteStructure Y)
    (hT : T.Γ ≠ ⊥) (p : UpperHalfSpace) :
    ∃ (L : ℝ) (m m₁ m₂ : UpperHalfSpace), 0 < L ∧
      T.manifoldDist (T.proj p) (T.proj m) = L / 2 ∧
      T.manifoldDist (T.proj p) (T.proj m₁) ≤ L / 4 ∧
      T.manifoldDist (T.proj m₁) (T.proj m) ≤ L / 4 ∧
      T.manifoldDist (T.proj p) (T.proj m₂) ≤ L / 4 ∧
      T.manifoldDist (T.proj m₂) (T.proj m) ≤ L / 4 ∧ T.proj m₁ ≠ T.proj m₂ := by
  obtain ⟨γ₀, hγ₀, hne, hmin⟩ := T.exists_mem_ne_one_forall_dist_le hT p
  have hL : 0 < dist p (γ₀ p) := dist_pos.2 fun h => hne (T.free γ₀ hγ₀ p h.symm)
  obtain ⟨c, hc, hc0, hcL⟩ := exists_isometry_geodesic p (γ₀ p)
  set L := dist p (γ₀ p) with hLdef
  have hsmall : ∀ γ ∈ T.Γ, dist p (γ p) < L → γ = 1 := by
    intro γ hγ hlt
    by_contra h1
    exact absurd (hmin γ hγ h1) (not_le.2 hlt)
  have hd : ∀ s t : ℝ, dist (c s) (c t) = |s - t| := fun s t => by
    rw [hc.dist_eq, Real.dist_eq]
  have d1 : dist p (c (L / 2)) = L / 2 := by
    rw [← hc0, hd, zero_sub, abs_neg, abs_of_pos (by linarith)]
  have d2 : dist p (c (L / 4)) = L / 4 := by
    rw [← hc0, hd, zero_sub, abs_neg, abs_of_pos (by linarith)]
  have d3 : dist (c (L / 4)) (c (L / 2)) = L / 4 := by
    rw [hd, abs_of_neg (by linarith)]
    ring
  have d4 : dist (γ₀ p) (c (3 * L / 4)) = L / 4 := by
    rw [← hcL, hd, abs_of_pos (by linarith)]
    ring
  have d5 : dist (c (3 * L / 4)) (c (L / 2)) = L / 4 := by
    rw [hd, abs_of_pos (by linarith)]
    ring
  refine ⟨L, c (L / 2), c (L / 4), c (3 * L / 4), hL, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine le_antisymm ((T.manifoldDist_proj_le _ _).trans d1.le) ?_
    obtain ⟨γ, hγ, hdγ⟩ := T.exists_mem_manifoldDist_eq p (c (L / 2))
    rw [hdγ]
    by_contra hlt
    rw [not_le] at hlt
    have h1 : dist p (γ p) < L := by
      have := dist_triangle p (γ (c (L / 2))) (γ p)
      rw [γ.dist_eq, dist_comm (c (L / 2)) p, d1] at this
      linarith
    rw [hsmall γ hγ h1] at hlt
    change dist p (c (L / 2)) < L / 2 at hlt
    linarith
  · exact (T.manifoldDist_proj_le _ _).trans d2.le
  · exact (T.manifoldDist_proj_le _ _).trans d3.le
  · rw [← T.proj_apply_of_mem hγ₀ p]
    exact (T.manifoldDist_proj_le _ _).trans d4.le
  · exact (T.manifoldDist_proj_le _ _).trans d5.le
  · intro heq
    obtain ⟨γ, hγ, hγm⟩ := T.proj_eq_iff_exists_mem.1 heq
    have h1 : dist p ((γ₀⁻¹ * γ) p) < L := by
      have e : dist p ((γ₀⁻¹ * γ) p) = dist (γ₀ p) (γ p) := by
        rw [← γ₀.dist_eq p ((γ₀⁻¹ * γ) p)]
        congr 1
        exact IsometryEquiv.apply_inv_self γ₀ (γ p)
      have := dist_triangle (γ₀ p) (c (3 * L / 4)) (γ p)
      rw [d4, ← hγm, γ.dist_eq, dist_comm (c (L / 4)) p, d2] at this
      rw [e]
      linarith
    have h2 : γ = γ₀ := by
      have := hsmall _ (T.Γ.mul_mem (T.Γ.inv_mem hγ₀) hγ) h1
      rwa [inv_mul_eq_one, eq_comm] at this
    rw [h2] at hγm
    have hfix : γ₀ (c (L / 2)) = c (L / 2) := by
      refine eq_of_dist_eq_of_isometry hc (s := L) (s' := 3 * L / 4) (by linarith) ?_ ?_
      · rw [hcL, γ₀.dist_eq, dist_comm, d1, ← hcL, hd, abs_of_neg (by linarith)]
        ring
      · rw [← hγm, γ₀.dist_eq, dist_comm, d3, hγm, dist_comm, d5]
    exact hne (T.free γ₀ hγ₀ _ hfix)

/-- A ball of the limit inside hyperbolic space: let `S` and `T` be complete hyperbolic
structures, and let every nontrivial element of the group of `S` move the points over `x` by
more than `4 L`. If `f` is a surjective map from the closed ball of radius `L` about `x` onto the
closed ball of radius `L` about `y` that satisfies the two bounds of a `(K, η)`-quasi-isometric
embedding for all pairs of distinct points, where `η ≥ 0`, then there is a map `W` from the
closed ball about `y` into the closed ball of radius `L` about the base point of `H³` with
`K⁻¹ d(W b, W b') - η ≤ d(b, b') ≤ K d(W b, W b') + η` for all `b`, `b'`. -/
theorem exists_map_of_surjective {X : Type u} [TopologicalSpace X] {Y : Type v}
    [TopologicalSpace Y] (S : CompleteStructure X) (T : CompleteStructure Y) {x : X} {y : Y}
    {L K η : ℝ} (hη : 0 ≤ η)
    (hinj : ∀ q, S.proj q = x → ∀ γ ∈ S.Γ, γ ≠ 1 → 4 * L < dist q (γ q))
    {f : {a : X // S.manifoldDist a x ≤ L} → {b : Y // T.manifoldDist b y ≤ L}}
    (hf : Function.Surjective f)
    (hd : ∀ a a', a ≠ a' →
      K⁻¹ * S.manifoldDist a.1 a'.1 - η ≤ T.manifoldDist (f a).1 (f a').1 ∧
        T.manifoldDist (f a).1 (f a').1 ≤ K * S.manifoldDist a.1 a'.1 + η) :
    ∃ W : {b : Y // T.manifoldDist b y ≤ L} → UpperHalfSpace,
      (∀ b, dist basePoint (W b) ≤ L) ∧
      ∀ b b', K⁻¹ * dist (W b) (W b') - η ≤ T.manifoldDist b.1 b'.1 ∧
        T.manifoldDist b.1 b'.1 ≤ K * dist (W b) (W b') + η := by
  obtain ⟨q, rfl⟩ := S.proj_surj x
  obtain ⟨s, hs, w, hτ⟩ := exists_similarity_apply_eq q basePoint
  set τ := similarity (LinearIsometryEquiv.refl ℝ ℂ) s hs w with hτdef
  have hex : ∀ b : {b : Y // T.manifoldDist b y ≤ L},
      ∃ (a : {a : X // S.manifoldDist a (S.proj q) ≤ L}) (u : UpperHalfSpace),
        f a = b ∧ S.proj u = a.1 ∧ dist q u ≤ L := by
    intro b
    obtain ⟨a, rfl⟩ := hf b
    obtain ⟨u, hu, hdu⟩ := S.exists_proj_eq_dist_eq q a.1
    refine ⟨a, u, rfl, hu, ?_⟩
    rw [hdu]
    exact (S.pseudoMetricSpace.dist_comm _ _).trans_le a.2
  choose A U hA hU1 hU2 using hex
  refine ⟨fun b => τ (U b), fun b => ?_, fun b b' => ?_⟩
  · rw [← hτ, τ.dist_eq]
    exact hU2 b
  · by_cases hbb' : b = b'
    · subst hbb'
      rw [dist_self, T.manifoldDist_eq_zero.2 rfl, mul_zero, mul_zero]
      exact ⟨by linarith, by linarith⟩
    · have hAne : A b ≠ A b' := fun hAA => hbb' (by rw [← hA b, ← hA b', hAA])
      have h1 := hd (A b) (A b') hAne
      rw [hA, hA, ← hU1, ← hU1, S.manifoldDist_proj_proj_of_forall_lt (hinj q rfl) (hU2 b)
        (hU2 b')] at h1
      rw [τ.dist_eq]
      exact h1

/-- **Limits of manifolds with growing injectivity radius.** Let the complete hyperbolic
manifolds `X n` with base points `x n` be such that for every `R` and all large `n` every
nontrivial element of the group of `X n` moves the points of `H³` over `x n` by more than `R`.
If the `X n` converge geometrically to a complete hyperbolic manifold, then the group of this
manifold is trivial. -/
theorem Γ_eq_bot_of_convergesGeometrically_of_forall_lt {X : ℕ → Type u}
    [∀ n, TopologicalSpace (X n)] {Y : Type v} [TopologicalSpace Y]
    {S : ∀ n, CompleteStructure (X n)} {x : ∀ n, X n} {T : CompleteStructure Y} {y : Y}
    (hinj : ∀ R : ℝ, ∃ N, ∀ n, N ≤ n → ∀ q, (S n).proj q = x n → ∀ γ ∈ (S n).Γ, γ ≠ 1 →
      R < dist q (γ q))
    (h : ConvergesGeometrically S x T y) : T.Γ = ⊥ := by
  by_contra hT
  obtain ⟨p, rfl⟩ := T.proj_surj y
  obtain ⟨L, m, m₁, m₂, hL, e0, e1, e2, e3, e4, hne⟩ := T.exists_two_midpoints hT p
  have hs₀ : 0 < T.manifoldDist (T.proj m₁) (T.proj m₂) :=
    lt_of_le_of_ne (T.manifoldDist_nonneg _ _) fun h0 => hne (T.manifoldDist_eq_zero.1 h0.symm)
  have hcomm : ∀ a b : Y, T.manifoldDist a b = T.manifoldDist b a :=
    fun a b => T.pseudoMetricSpace.dist_comm a b
  have hp : T.manifoldDist (T.proj p) (T.proj p) ≤ L := by
    rw [T.manifoldDist_eq_zero.2 rfl]
    exact hL.le
  have hm : T.manifoldDist (T.proj m) (T.proj p) ≤ L := by
    rw [hcomm, e0]
    linarith
  have hm₁ : T.manifoldDist (T.proj m₁) (T.proj p) ≤ L := by
    rw [hcomm]
    linarith
  have hm₂ : T.manifoldDist (T.proj m₂) (T.proj p) ≤ L := by
    rw [hcomm]
    linarith
  obtain ⟨N', hN'⟩ := hinj (4 * L)
  have key : ∀ k : ℕ, ∃ (K η : ℝ) (a b c₁ c₂ : UpperHalfSpace), 1 ≤ K ∧
      K ≤ 1 + 1 / ((k : ℝ) + 1) ∧ 0 ≤ η ∧ η ≤ 1 / ((k : ℝ) + 1) ∧ dist basePoint a ≤ L ∧
      dist basePoint b ≤ L ∧ dist basePoint c₁ ≤ L ∧ dist basePoint c₂ ≤ L ∧
      L / 2 ≤ K * dist a b + η ∧ K⁻¹ * dist a c₁ - η ≤ L / 4 ∧ K⁻¹ * dist c₁ b - η ≤ L / 4 ∧
      K⁻¹ * dist a c₂ - η ≤ L / 4 ∧ K⁻¹ * dist c₂ b - η ≤ L / 4 ∧
      T.manifoldDist (T.proj m₁) (T.proj m₂) ≤ K * dist c₁ c₂ + η := by
    intro k
    have hη : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨N, hN⟩ := h (1 / ((k : ℝ) + 1)) hη L hL
    obtain ⟨f, hf, -⟩ := hN (max (max N N') k + 1)
      (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) (Nat.lt_succ_self _))
    have hnN' : N' ≤ max (max N N') k + 1 :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_succ _)
    have hnk : (k : ℝ) + 1 ≤ ((max (max N N') k + 1 : ℕ) : ℝ) := by
      have : k + 1 ≤ max (max N N') k + 1 := Nat.succ_le_succ (le_max_right _ _)
      exact_mod_cast this
    have hnpos : (0 : ℝ) < ((max (max N N') k + 1 : ℕ) : ℝ) := by positivity
    obtain ⟨W, hW1, hW2⟩ := exists_map_of_surjective
      (S (max (max N N') k + 1)) T (x := x (max (max N N') k + 1)) (y := T.proj p) (L := L)
      (K := 1 + 1 / ((max (max N N') k + 1 : ℕ) : ℝ)) (η := 1 / ((k : ℝ) + 1))
      hη.le (hN' _ hnN') (f := f) hf.1.2 hf.2
    refine ⟨1 + 1 / ((max (max N N') k + 1 : ℕ) : ℝ), 1 / ((k : ℝ) + 1), W ⟨T.proj p, hp⟩,
      W ⟨T.proj m, hm⟩, W ⟨T.proj m₁, hm₁⟩, W ⟨T.proj m₂, hm₂⟩, ?_, ?_, hη.le, le_rfl,
      hW1 _, hW1 _, hW1 _, hW1 _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : (0 : ℝ) ≤ 1 / ((max (max N N') k + 1 : ℕ) : ℝ) := by positivity
      linarith
    · have := one_div_le_one_div_of_le (by positivity) hnk
      linarith
    · exact e0 ▸ (hW2 ⟨T.proj p, hp⟩ ⟨T.proj m, hm⟩).2
    · exact (hW2 ⟨T.proj p, hp⟩ ⟨T.proj m₁, hm₁⟩).1.trans e1
    · exact (hW2 ⟨T.proj m₁, hm₁⟩ ⟨T.proj m, hm⟩).1.trans e2
    · exact (hW2 ⟨T.proj p, hp⟩ ⟨T.proj m₂, hm₂⟩).1.trans e3
    · exact (hW2 ⟨T.proj m₂, hm₂⟩ ⟨T.proj m, hm⟩).1.trans e4
    · exact (hW2 ⟨T.proj m₁, hm₁⟩ ⟨T.proj m₂, hm₂⟩).2
  obtain ⟨a, b, c₁, c₂, f1, f2, f3, f4, f5, f6⟩ := exists_four_points_of_forall basePoint key
  have hab : a ≠ b := by
    intro hab
    rw [hab, dist_self] at f1
    linarith
  have hc : c₁ = c₂ := eq_of_dist_le_half hab (by linarith) (by linarith) (by linarith)
    (by linarith)
  rw [hc, dist_self] at f6
  linarith

end CompleteStructure

end Hyperbolic
