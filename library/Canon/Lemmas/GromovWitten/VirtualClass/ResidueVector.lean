/-
The vectors of residues of stable maps with simple poles.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.PolarJoinBranch
import Canon.Lemmas.GromovWitten.VirtualClass.PolarJoinExists
import Canon.Lemmas.GromovWitten.VirtualClass.PolarJoinStable
import Canon.Lemmas.GromovWitten.VirtualClass.PolarRelabel
import Canon.Lemmas.GromovWitten.VirtualClass.SimplePolarMap
import Canon.Lemmas.GromovWitten.VirtualClass.StableVertex

/-!
# The vectors of polar maps

A vector of polar parts and a constant belong to a function on a stable curve, and this function,
joined with spheres, is a polar map.  If the poles are simple, the polar map determines the vector,
and for every numbering of the poles there is one.

## Main definitions

* `GromovWitten.IsPolarMapOf`: the polar maps that belong to a vector.

## Main results

* `GromovWitten.IsPolarMapOf.exists_isIso`: they are isomorphic.
* `GromovWitten.PolarMap.IsStable.exists_isPolarMapOf`: every stable polar map with simple poles
  belongs to a vector.
* `GromovWitten.IsPolarMapOf.mk_eq`: this vector is unique, up to the numbering of the poles.
-/

open Function Set Filter Topology OnePoint StableMappingClass.Moduli StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

noncomputable section

namespace GromovWitten

open FixedMaps

section General

variable {g n N : ℕ} {μ k : Fin n → ℕ} {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ}

/-- The polar map `P` **belongs to the vector** `x` of polar parts and the constant `c`: it is the
function that belongs to them, joined with spheres. -/
def IsPolarMapOf (C : StableNodalCurve g n) (z : Fin n → C.carrier → ℂ)
    (x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)) (c : ℂ) (P : PolarMap μ) : Prop :=
  ∃ f t i j, IsVertexFunction C z x c f ∧ IsPolarJoin C x f P t i j

/-- Isomorphisms carry root vectors to root vectors. -/
theorem PolarMap.IsRootVector.map {P P' : PolarMap μ} {i : Fin n} {t : ℂ}
    (ht : P.IsRootVector i t) {e : RiemannSurface.Biholomorph P.curve.carrier P'.curve.carrier}
    (he : P.IsIso P' e) : P'.IsRootVector i (curveDeriv e.toEquiv (P.curve.mark i) t) :=
  PolarMap.isRootVector_of_comp (isLocalDiffeomorphAt_of_injOn isOpen_univ
    e.mdifferentiable_toFun.mdifferentiableOn e.toEquiv.injective.injOn (mem_univ _)) (he.2.1 i)
    (ht.congr fun y => congrArg (_ / chartInfty ·) (he.2.2 y).symm)

/-- The tangent vectors at the poles of a function, joined with spheres, are root vectors. -/
theorem IsPolarJoin.isRootVector (hz : IsMarkCoordinates N z) (hμ : ∀ i, 0 < μ i)
    {C : StableNodalCurve g n} {x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)} {f : C.carrier → ℂ}
    (hf : IsPolarFunction C (polarParts x (z C)) f) {P : PolarMap μ} {t : Fin n → ℂ}
    {i : C.carrier → P.curve.carrier} {j : Fin n → OnePoint ℂ → P.curve.carrier}
    (h : IsPolarJoin C x f P t i j) (l : Fin n) : P.IsRootVector l (t l) := by
  obtain ⟨P', t', i', j', -, ht', h'⟩ := exists_isPolarJoin hz hμ hf
  obtain ⟨e, he, het, -⟩ := h'.exists_isIso h
  exact het l ▸ (ht' l).map he

/-- **The polar map of a vector exists.** -/
theorem exists_isPolarMapOf (hz : IsMarkCoordinates N z) (hμ : ∀ i, 0 < μ i)
    {C : StableNodalCurve g n} {x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)} {c : ℂ}
    (h : ∃ f, IsVertexFunction C (z C) x c f) : ∃ P : PolarMap μ, P.IsStable g ∧
      IsPolarMapOf C (z C) x c P := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨P, t, i, j, hP, -, h⟩ := exists_isPolarJoin hz hμ hf.isPolarFunction
  exact ⟨P, hP, f, t, i, j, hf, h⟩

/-- **The polar map of a vector is unique.** -/
theorem IsPolarMapOf.exists_isIso (hg : 2 < 2 * g + n) (hz : IsMarkCoordinates (N + 1) z)
    (hN : ∀ i, μ i ≤ N) (hμ : ∀ i, 0 < μ i) {C C' : StableNodalCurve g n}
    {x : (polarBundle g μ k).fibre C} {x' : (polarBundle g μ k).fibre C'} {c : ℂ}
    {P P' : PolarMap μ} (h : IsPolarMapOf C (z C) x c P) (h' : IsPolarMapOf C' (z C') x' c P')
    (hx : CurveBundle.Total.mk x = .mk x') : ∃ e, P.IsIso P' e := by
  obtain ⟨f, t, i, j, hf, h⟩ := h
  obtain ⟨f', t', i', j', hf', h'⟩ := h'
  obtain ⟨φ, hφ, rfl⟩ := CurveBundle.Total.mk_eq_mk_iff.1 hx
  have hu := (existsUnique_isVertexFunction hg hμ (hz.order_mark C) ⟨f, hf.isPolarFunction⟩
    c).unique hf (IsVertexFunction.comp hz hN hμ hφ hf').1
  obtain ⟨e, he, -⟩ := (h.exists_iso_iff hz hN hμ hf.isPolarFunction hf'.isPolarFunction h').2
    ⟨φ, hφ, rfl, fun y _ => (congrFun hu y).symm⟩
  exact ⟨e, he⟩

end General

section Simple

variable {g d N : ℕ} {z : ∀ C : StableNodalCurve g d, Fin d → C.carrier → ℂ}

/-- A simple pole has one root vector, the residue. -/
theorem PolarMap.existsUnique_isRootVector (P : PolarMap fun _ : Fin d => 1) (k : Fin d) :
    ∃! t, P.IsRootVector k t := by
  set p := P.curve.mark k
  have hord : meromorphicOrderAt ((fun x => chartInfty (P.toFun x)) ∘ (chartAt ℂ p).symm)
      (chartAt ℂ p p) = (1 : ℤ) := P.order_mark k
  obtain ⟨h, hh, h0, he⟩ := (meromorphicOrderAt_eq_int_iff
    (meromorphicAt_of_meromorphicOrderAt_ne_zero (by simp [hord]))).1 hord
  have ht : Tendsto (fun y => (h (chartAt ℂ p y))⁻¹) (𝓝[≠] p) (𝓝 (h (chartAt ℂ p p))⁻¹) :=
    (hh.continuousAt.tendsto.inv₀ h0).comp
      ((tendsto_chartAt_punctured p).mono_right nhdsWithin_le_nhds)
  have hk : P.IsRootVector k (h (chartAt ℂ p p))⁻¹ := by
    rw [PolarMap.IsRootVector, pow_one]
    refine ht.congr' ?_
    filter_upwards [(tendsto_chartAt_punctured p).eventually he, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))]
      with y hy hyp hys
    rw [comp_apply, (chartAt ℂ p).left_inv hys] at hy
    have h1 : chartAt ℂ p y - chartAt ℂ p p ≠ 0 := sub_ne_zero.2 fun h =>
      hyp ((chartAt ℂ p).injOn hys (mem_chart_source ℂ p) h)
    rw [hy, zpow_one, smul_eq_mul, pow_one, div_mul_cancel_left₀ h1]
  have : (𝓝[≠] p).NeBot := (tendsto_chartAt_symm_punctured p).neBot
  exact ⟨_, hk, fun t' ht' => by simpa using tendsto_nhds_unique ht' hk⟩

/-- The polar map with the pole `k` as number `σ k`. -/
def PolarMap.renumber (P : PolarMap fun _ : Fin d => 1) (σ : Equiv.Perm (Fin d)) :
    PolarMap fun _ : Fin d => 1 where
  curve := { P.curve with
    mark := P.curve.mark ∘ σ.symm
    injective_mark := P.curve.injective_mark.comp σ.symm.injective
    mark_ne_branch := fun k => P.curve.mark_ne_branch (σ.symm k) }
  toFun := P.toFun
  mdifferentiable := P.mdifferentiable
  toFun_node := P.toFun_node
  toFun_eq_infty_iff x := (P.toFun_eq_infty_iff x).trans (by rw [σ.symm.surjective.range_comp])
  order_mark k := P.order_mark (σ.symm k)

variable {C C' : StableNodalCurve g d} {x x' : ∀ _ : Fin d, ℂ × (Fin (1 - 1) → ℂ)}
  {f : C.carrier → ℂ} {P P' : PolarMap fun _ : Fin d => 1} {t : Fin d → ℂ}
  {i : C.carrier → P.curve.carrier} {j : Fin d → OnePoint ℂ → P.curve.carrier} {c c' : ℂ}

/-- A stable polar map is so with any numbering of the poles. -/
theorem PolarMap.IsStable.renumber (hP : P.IsStable g) (σ : Equiv.Perm (Fin d)) :
    (P.renumber σ).IsStable g where
  connected := hP.connected
  genus_eq := hP.genus_eq
  stable x hx := by
    have h : (P.renumber σ).curve.specialSet = P.curve.specialSet :=
      congrArg (P.curve.branchSet ∪ ·) (σ.symm.surjective.range_comp P.curve.mark)
    rw [h]
    exact hP.stable x hx

/-- The poles and the marks can be renumbered. -/
theorem IsPolarJoin.renumber (h : IsPolarJoin C x f P t i j) (σ : Equiv.Perm (Fin d)) :
    IsPolarJoin (relabelMarks σ C) (relabelPolar (σ := σ) (fun _ => rfl) x) f (P.renumber σ)
      (t ∘ σ.symm) i (j ∘ σ.symm) where
  curve := h.curve
  sphere k := h.sphere (σ.symm k)
  bijective := by
    have h1 := h.bijective.comp (Equiv.sumCongr (.refl C.carrier) ((σ.symm.subtypeEquiv
      (p := fun k => (x (σ.symm k)).1 = 0) fun _ => Iff.rfl).prodCongr
        (.refl (OnePoint ℂ)))).bijective
    refine (congrArg Bijective (funext fun y => ?_)).mp h1
    cases y <;> rfl
  apply_curve y hy := h.apply_curve y fun k hk => by
    simpa using hy (σ k) (by simpa [relabelPolar] using hk)
  apply_sphere k := h.apply_sphere (σ.symm k)
  mem_nodePairs z := (h.mem_nodePairs z).trans (or_congr_right σ.symm.surjective.exists)
  mark_curve k := h.mark_curve (σ.symm k)
  mark_sphere k := h.mark_sphere (σ.symm k)
  vector_curve k := h.vector_curve (σ.symm k)
  vector_sphere k := h.vector_sphere (σ.symm k)

/-- **Every stable polar map with simple poles** belongs to a vector. -/
theorem PolarMap.IsStable.exists_isPolarMapOf (hP : P.IsStable g) (hg : 2 < 2 * g + d)
    (hz : IsMarkCoordinates N z) :
    ∃ (C : StableNodalCurve g d) (x : ∀ _ : Fin d, ℂ × (Fin (1 - 1) → ℂ)) (c : ℂ),
      IsPolarMapOf C (z C) x c P := by
  choose t ht _ using P.existsUnique_isRootVector
  obtain ⟨C, x, f, i, j, hf, h⟩ := exists_isPolarJoin_of_isStable hg hz hP ht
  refine ⟨C, x, (polarBranch C x f).sum / (polarBranch C x f).card, f, t, i, j, ⟨hf, ?_⟩, h⟩
  refine (mul_div_cancel₀ _ (Nat.cast_ne_zero.2 fun h0 => ?_)).symm
  have h1 := hf.card_polarBranch (fun _ => one_pos) (hz.order_mark C)
  rw [h0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  omega

open scoped Classical in
/-- **The branch points** of the polar map of a vector are those of the vector. -/
theorem IsPolarMapOf.branchPoints_eq (hz : IsMarkCoordinates N z)
    (h : IsPolarMapOf C (z C) x c P) :
    branchPoints P.curve P.toFun = (vertexBranch C (z C) x c).map (↑) := by
  obtain ⟨f, t, i, j, hf, h⟩ := h
  have h1 := h.branchPoints_eq (hf.isPolarFunction.hasMarkPoles_polarParts (fun _ => one_pos)
    (hz.order_mark C))
  rwa [Multiset.filter_eq_self.2 fun b hb => ne_of_mem_of_not_mem hb P.infty_notMem_branchPoints,
    ← hf.vertexBranch_eq] at h1

/-- The constant is the mean of the branch points. -/
theorem IsPolarMapOf.const_eq (hg : 2 < 2 * g + d) (hz : IsMarkCoordinates N z)
    (h : IsPolarMapOf C (z C) x c P) (h' : IsPolarMapOf C' (z C') x' c' P')
    (hB : branchPoints P.curve P.toFun = branchPoints P'.curve P'.toFun) : c = c' := by
  have h1 : vertexBranch C (z C) x c = vertexBranch C' (z C') x' c' :=
    Multiset.map_injective OnePoint.coe_injective
      ((h.branchPoints_eq hz).symm.trans (hB.trans (h'.branchPoints_eq hz)))
  obtain ⟨f, -, -, -, hf, -⟩ := h
  obtain ⟨f', -, -, -, hf', -⟩ := h'
  have h2 := hf.sum_polarBranch
  have h3 := hf'.sum_polarBranch
  have h4 := hf.isPolarFunction.card_polarBranch (fun _ => one_pos) (hz.order_mark C)
  rw [← hf.vertexBranch_eq] at h2 h4
  rw [← hf'.vertexBranch_eq, ← h1, h2] at h3
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 fun h0 => ?_) h3
  rw [h0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h4
  omega

/-- **The vector of a polar map is unique**, up to the numbering of the poles. -/
theorem IsPolarMapOf.mk_eq (hg : 2 < 2 * g + d) (hz : IsMarkCoordinates N z)
    (h : IsPolarMapOf C (z C) x c P) (h' : IsPolarMapOf C' (z C') x' c' P')
    {σ : Equiv.Perm (Fin d)}
    {e : RiemannSurface.Biholomorph (P.renumber σ).curve.carrier P'.curve.carrier}
    (he : (P.renumber σ).IsIso P' e) {m : Fin d → ℕ} {l : ℕ} :
    CurveBundle.Total.mk (V := (polarBundle g (fun _ => 1) m).sum (.trivial g d fun _ : Unit => l))
        (C := C') (x', fun _ => c') =
      .mk (C := relabelMarks σ C) (relabelPolar (σ := σ) (fun _ => rfl) x, fun _ => c) := by
  have hB : branchPoints P.curve P.toFun = branchPoints P'.curve P'.toFun :=
    (congrArg (branchPoints (P.renumber σ).curve) (funext he.2.2).symm).trans
      (branchPoints_comp_right he.1 _)
  have hc := h.const_eq hg hz h' hB
  obtain ⟨f, t, i, j, hf, h⟩ := h
  obtain ⟨f', t', i', j', hf', h'⟩ := h'
  have ht (k) : (P.renumber σ).IsRootVector k (t (σ.symm k)) :=
    h.isRootVector hz (fun _ => one_pos) hf.isPolarFunction (σ.symm k)
  have h1 := (h.renumber σ).map (t' := t') he fun k => (P'.existsUnique_isRootVector k).unique
    ((ht k).map he) (h'.isRootVector hz (fun _ => one_pos) hf'.isPolarFunction k)
  obtain ⟨φ, hφ, hi, h0, -⟩ := h1.exists_isNodalIso h'
  have h2 := h1.fst_eq_markDeriv h' hφ hi h0
  exact (CurveBundle.Total.mk_eq_mk_iff.2 ⟨φ, hφ, Prod.ext (funext fun k =>
    Prod.ext (h2 k).symm (funext fun j => Fin.elim0 j)) (funext fun _ => hc)⟩).symm

end Simple

end GromovWitten
