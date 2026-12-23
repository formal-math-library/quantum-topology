import Canon.Lemmas.LatticeConjectures.LevinWen.General.NetProduct
import Canon.Lemmas.LatticeConjectures.LevinWen.General.Region
import Canon.Lemmas.LatticeConjectures.LevinWen.General.VertexAdjoint

/-!
# The adjoint of loops

The adjoint of a string operator with vacuum bonds at the free darts is the one of the dual
strings: at each vertex the bonds are bent, and the bends at the two ends of a glued edge cancel.
So the plaquette operator of a region is self-adjoint.

## Main results

* `LatticeConjectures.LevinWenNet.conjTranspose_net`
* `LatticeConjectures.LevinWenNet.conjTranspose_loopNet`
* `LatticeConjectures.LevinWenNet.conjTranspose_netPlaquette`
-/

-- the sums over bonds need a larger search for instances
set_option synthInstance.maxSize 1024

open Matrix

namespace LatticeConjectures.LevinWenNet

open FusionTheory CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] {T : FusionTheory M} {Γ : CombinatorialMapB D V E F} {dir : E → D}

variable (T Γ dir) in
/-- The bend of the bond at a dart: itself where the edge of the dart leaves along `dir`, its
conjugate where it comes in. -/
noncomputable def dartBend (d : D) (g h : Bond T) : ℂ :=
  if dir (Γ.edge d) = d then bondBend T g h else star (bondBend T g h)

/-- A bond of vacuum strings is kept by the bend at a dart. -/
theorem dartBend_unitBond (d : D) (x : M) (h : Bond T) :
    dartBend T Γ dir d (unitBond T x) h = if h = unitBond T x then 1 else 0 := by
  unfold dartBend
  rw [bondBend_unitBond]
  split_ifs <;> simp

/-- The adjoint of the vertex factor at a root is the one of the dual strings, in bonds bent at
the three darts. The function `ext` may be anything that agrees with the summation variable on
the darts of the vertex. -/
theorem star_rootMatrix_apply [DecidableEq V] (hΓ : Γ.IsTrivalent) {r : D} (hr : Γ.IsRoot dir r)
    {v : V} (hv : Γ.vert r = v) (σ : D → M) (g : D → Bond T)
    (ext : ({d // Γ.vert d = v} → Bond T) → D → Bond T)
    (hext : ∀ z d (h : Γ.vert d = v), ext z d = z ⟨d, h⟩) (x' x : State T) :
    star (rootMatrix T Γ dir σ g r x' x) =
      ∑ z : {d // Γ.vert d = v} → Bond T,
        (∏ d : {d // Γ.vert d = v}, dartBend T Γ dir d.1 (g d.1) (z d)) *
          rootMatrix T Γ dir (fun d => T.dual (σ d)) (ext z) r x x' := by
  obtain ⟨hv1, hv2⟩ := vert_legs (Γ := Γ) (dir := dir) r
  obtain ⟨n1, n2, n3⟩ := legs_ne hΓ dir r
  have hprod : ∀ f : {d // Γ.vert d = v} → ℂ,
      ∏ d, f d = f ⟨_, hv1.trans hv⟩ * f ⟨_, hv2.trans hv⟩ * f ⟨r, hv⟩ := by
    intro f
    have : (Finset.univ : Finset {d // Γ.vert d = v}) =
        {⟨_, hv1.trans hv⟩, ⟨_, hv2.trans hv⟩, ⟨r, hv⟩} := by
      ext d
      obtain ⟨d, hd⟩ := d
      simpa using eq_root_or_leg hΓ (dir := dir) (hd.trans hv.symm)
    rw [this, Finset.prod_insert (by simp [n1, n2]), Finset.prod_pair (by simp [n3]), mul_assoc]
  rw [← (rootFiberEquiv hΓ dir hv (Bond T)).symm.sum_comp]
  have hz : ∀ t : Bond T × Bond T × Bond T,
      ext ((rootFiberEquiv hΓ dir hv _).symm t) (Γ.firstLeg dir r) = t.1 ∧
      ext ((rootFiberEquiv hΓ dir hv _).symm t) (Γ.secondLeg dir r) = t.2.1 ∧
      ext ((rootFiberEquiv hΓ dir hv _).symm t) r = t.2.2 := by
    intro t
    rw [hext _ _ (hv1.trans hv), hext _ _ (hv2.trans hv), hext _ _ hv]
    simp [rootFiberEquiv, n1.symm, n2.symm, n3.symm]
  have hlab : cornerLabels Γ dir (fun d => T.dual (σ d)) r =
      (T.dual (cornerLabels Γ dir σ r).1, T.dual (cornerLabels Γ dir σ r).2.1,
        T.dual (cornerLabels Γ dir σ r).2.2) := by
    unfold cornerLabels
    split_ifs <;> rfl
  have hcore : star (vertexCore T (cornerLabels Γ dir σ r) (g (Γ.firstLeg dir r))
      (g (Γ.secondLeg dir r)) (g r) x' x) = ∑ t : Bond T × Bond T × Bond T,
        bondBend T (g (Γ.firstLeg dir r)) t.1 * bondBend T (g (Γ.secondLeg dir r)) t.2.1 *
            star (bondBend T (g r) t.2.2) *
          vertexCore T (cornerLabels Γ dir (fun d => T.dual (σ d)) r) t.1 t.2.1 t.2.2 x x' := by
    rw [← conjTranspose_apply, conjTranspose_vertexCore]
    simp [Matrix.sum_apply, Fintype.sum_prod_type, hlab]
  by_cases ho : dir (Γ.edge r) = r
  · obtain ⟨l1, l2, -⟩ := root_out hΓ hr ho
    rw [rootMatrix, if_pos ho, Matrix.map_apply, hcore, star_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    obtain ⟨z1, z2, z3⟩ := hz t
    simp only [hprod, dartBend, if_pos ho, if_neg l1, if_neg l2, rootMatrix, z1, z2, z3,
      Matrix.map_apply, ← hext _ _ (hv1.trans hv), ← hext _ _ (hv2.trans hv), ← hext _ _ hv,
      star_mul', star_star]
  · obtain ⟨l1, l2, -⟩ := root_in hΓ hr ho
    rw [rootMatrix, if_neg ho, hcore]
    refine Finset.sum_congr rfl fun t _ => ?_
    obtain ⟨z1, z2, z3⟩ := hz t
    simp only [hprod, dartBend, if_neg ho, if_pos l1, if_pos l2, rootMatrix, z1, z2, z3,
      ← hext _ _ (hv1.trans hv), ← hext _ _ (hv2.trans hv), ← hext _ _ hv]

variable [DecidableEq V]

omit [DecidableEq V] in
/-- The bends at the glued edges cancel against a non-zero vertex factor of the dual strings:
what is left is that both ends of each glued edge agree. -/
theorem sum_dartBend_glued (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) {W : Finset V}
    {gl : Finset D} (hR : IsRegion Γ W gl) {β h : D → Bond T} {σ : D → M} {y' y : V → State T}
    {ρ : V → D} (hρ : ∀ v, Γ.vert (ρ v) = v ∧ Γ.IsRoot dir (ρ v))
    (hne : ∏ v ∈ W, rootMatrix T Γ dir σ h (ρ v) (y' v) (y v) ≠ 0) :
    (∑ g : D → Bond T,
      if (∀ d ∈ gl, g (Γ.flip d) = g d) ∧ ∀ d, d ∉ gl → g d = β d then
        ∏ d ∈ gl, dartBend T Γ dir d (g d) (h d) else 0) =
      if ∀ d ∈ gl, h (Γ.flip d) = h d then 1 else 0 := by
  classical
  rw [sum_glued hdir.1 hR.flip_mem β fun d x => dartBend T Γ dir d x (h d)]
  have hfit : ∀ d, Γ.vert d ∈ W → (h d).1.2.2.1 = (h d).2.1 := by
    intro d hd
    obtain ⟨hv, hr⟩ := hρ (Γ.vert d)
    exact (bondFits_of_rootMatrix_ne_zero hdir hΓ hr (Finset.prod_ne_zero_iff.1 hne _ hd)
      hv.symm).2.2.2.1
  have hor : ∀ d, dir (Γ.edge d) = d ∨ dir (Γ.edge d) = Γ.flip d := fun d =>
    (Γ.edge_eq_iff d (dir (Γ.edge d))).1 (hdir.1 (Γ.edge d)).symm
  have hedge : ∀ d ∈ gl.filter (fun d => dir (Γ.edge d) = d),
      (∑ x : Bond T, dartBend T Γ dir d x (h d) * dartBend T Γ dir (Γ.flip d) x (h (Γ.flip d))) =
      if h d = h (Γ.flip d) then 1 else 0 := by
    intro d hd
    obtain ⟨hd, hout⟩ := Finset.mem_filter.1 hd
    have hin : dir (Γ.edge (Γ.flip d)) ≠ Γ.flip d := by
      rw [edge_flip_apply, hout]
      exact (Γ.flip_ne d).symm
    simp only [dartBend, if_pos hout, if_neg hin]
    rw [sum_bondBend_mul_star]
    exact if_congr (and_iff_left (hfit d (hR.vert_mem d hd))) rfl rfl
  rw [Finset.prod_congr rfl hedge]
  by_cases hc : ∀ d ∈ gl, h (Γ.flip d) = h d
  · rw [if_pos hc]
    exact Finset.prod_eq_one fun d hd => if_pos (hc d (Finset.mem_filter.1 hd).1).symm
  · rw [if_neg hc]
    by_contra hprod
    have hP : ∀ d ∈ gl.filter (fun d => dir (Γ.edge d) = d), h d = h (Γ.flip d) := fun d hd =>
      (ite_ne_right_iff.1 (Finset.prod_ne_zero_iff.1 hprod d hd)).1
    refine hc fun d hd => (hor d).elim
      (fun ho => (hP d (Finset.mem_filter.2 ⟨hd, ho⟩)).symm) fun ho => ?_
    have := hP _ (Finset.mem_filter.2 ⟨hR.flip_mem d hd, by rw [edge_flip_apply, ho]⟩)
    rwa [Γ.flip_flip] at this

variable [Fintype V]

/-- **The adjoint of a string operator with vacuum bonds at the free darts** is the one of the
dual strings. -/
theorem conjTranspose_net (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) {W : Finset V}
    {gl : Finset D} (hR : IsRegion Γ W gl) (σ : D → M) {β : D → Bond T}
    (hβ : ∀ d ∈ freeDarts Γ W gl, ∃ x, β d = unitBond T x) :
    (net T Γ dir W gl σ β)ᴴ = net T Γ dir W gl (fun d => T.dual (σ d)) β := by
  classical
  obtain ⟨ρ, hρ, huniq⟩ := exists_rootAt hΓ hdir
  ext y y'
  rw [conjTranspose_apply, net_apply hρ huniq, net_apply hρ huniq]
  by_cases hoff : ∀ v, v ∉ W → y' v = y v
  swap
  · rw [if_neg hoff, if_neg fun h => hoff fun v hv => (h v hv).symm, star_zero]
  rw [if_pos hoff, if_pos fun v hv => (hoff v hv).symm]
  let restr : (D → Bond T) ≃ ∀ v : V, {d // Γ.vert d = v} → Bond T :=
    { toFun := fun z v d => z d.1
      invFun := fun Z d => Z (Γ.vert d) ⟨d, rfl⟩
      left_inv := fun z => rfl
      right_inv := fun Z => by
        funext v ⟨d, hd⟩
        subst hd
        rfl }
  -- the vertex factors, bent at all darts of the region
  have hvert : ∀ g : D → Bond T,
      star (∏ v ∈ W, rootMatrix T Γ dir σ g (ρ v) (y' v) (y v)) = ∑ h : D → Bond T,
        if ∀ d, Γ.vert d ∉ W → h d = β d then
          ((∏ d ∈ freeDarts Γ W gl, dartBend T Γ dir d (g d) (h d)) *
            ∏ d ∈ gl, dartBend T Γ dir d (g d) (h d)) *
          ∏ v ∈ W, rootMatrix T Γ dir (fun d => T.dual (σ d)) h (ρ v) (y v) (y' v)
        else 0 := by
    intro g
    rw [star_prod]
    have hroot := fun v => star_rootMatrix_apply hΓ (hρ v).2 (hρ v).1 σ g
      (fun Z x => if h : Γ.vert x = v then Z ⟨x, h⟩ else β x) (fun Z x h => dif_pos h)
      (y' v) (y v)
    simp only [hroot]
    rw [← sum_agree_prod W (fun v (d : {d // Γ.vert d = v}) => β d.1), ← restr.sum_comp]
    refine Finset.sum_congr rfl fun z _ => ?_
    refine if_congr ⟨fun h d hd => congrFun (h _ hd) ⟨d, rfl⟩,
      fun h v hv => funext fun d => h d.1 (d.2.symm ▸ hv)⟩ ?_ rfl
    rw [← prod_region_darts hR (fun d => dartBend T Γ dir d (g d) (z d)), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    congr 1
    exact congrFun (congrFun (rootMatrix_congr (fun d _ => rfl)
      fun d hd => dif_pos (hd.trans (hρ v).1)) _) _
  simp only [star_sum, apply_ite star, star_zero, hvert, Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hout : ∀ d, Γ.vert d ∉ W → h d = β d
  swap
  · rw [if_neg fun e => hout fun d hd => e.2 d fun hg => hd (hR.vert_mem d hg)]
    exact Finset.sum_eq_zero fun g _ => by simp [hout]
  simp only [if_pos hout]
  generalize hX : ∏ v ∈ W, rootMatrix T Γ dir (fun d => T.dual (σ d)) h (ρ v) (y v) (y' v) = X
  rcases eq_or_ne X 0 with rfl | hne
  · simp
  rw [← hX] at hne
  have hfree : ∀ g : D → Bond T,
      (if (∀ d ∈ gl, g (Γ.flip d) = g d) ∧ ∀ d, d ∉ gl → g d = β d then
          ((∏ d ∈ freeDarts Γ W gl, dartBend T Γ dir d (g d) (h d)) *
            ∏ d ∈ gl, dartBend T Γ dir d (g d) (h d)) * X
        else 0) =
      ((∏ d ∈ freeDarts Γ W gl, dartBend T Γ dir d (β d) (h d)) * X) *
        if (∀ d ∈ gl, g (Γ.flip d) = g d) ∧ ∀ d, d ∉ gl → g d = β d then
          ∏ d ∈ gl, dartBend T Γ dir d (g d) (h d) else 0 := by
    intro g
    split_ifs with hg
    · rw [Finset.prod_congr rfl (g := fun d => dartBend T Γ dir d (β d) (h d)) fun d hd => by
        rw [hg.2 d (Finset.mem_filter.1 hd).2.2]]
      ring
    · rw [mul_zero]
  rw [Finset.sum_congr rfl fun g _ => hfree g, ← Finset.mul_sum,
    sum_dartBend_glued hΓ hdir hR hρ hne]
  have hb : ∀ d ∈ freeDarts Γ W gl,
      dartBend T Γ dir d (β d) (h d) = if h d = β d then 1 else 0 := fun d hd => by
    obtain ⟨x, hx⟩ := hβ d hd
    rw [hx, dartBend_unitBond]
  rw [Finset.prod_congr rfl hb]
  by_cases hg : (∀ d ∈ gl, h (Γ.flip d) = h d) ∧ ∀ d, d ∉ gl → h d = β d
  · rw [if_pos hg, if_pos hg.1, Finset.prod_eq_one, one_mul, mul_one]
    exact fun d hd => if_pos (hg.2 d (Finset.mem_filter.1 hd).2.2)
  · rw [if_neg hg]
    by_contra hne'
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne'
    refine hg ⟨(ite_ne_right_iff.1 h2).1, fun d hd => ?_⟩
    by_cases hW : Γ.vert d ∈ W
    · exact (ite_ne_right_iff.1 (Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h1) d
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hW, hd⟩))).1
    · exact hout d hW

/-- The adjoint of an operator of loops is the one of the dual strings. -/
theorem conjTranspose_loopNet (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) {W : Finset V}
    {gl : Finset D} (hR : IsRegion Γ W gl) (σ : D → M) :
    (loopNet T Γ dir W gl σ)ᴴ = loopNet T Γ dir W gl fun d => T.dual (σ d) := by
  unfold loopNet
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  split_ifs with hβ
  · exact conjTranspose_net hΓ hdir hR σ hβ.1
  · exact conjTranspose_zero

variable [DecidableEq F]

/-- **The plaquette operator of a region is self-adjoint.** -/
theorem conjTranspose_netPlaquette (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) {W : Finset V}
    {gl : Finset D} (hR : IsRegion Γ W gl) (p : F) :
    (netPlaquette T Γ dir W gl p)ᴴ = netPlaquette T Γ dir W gl p := by
  have hdual : ∀ s, (fun d => T.dual (faceLabel T Γ p s d)) = faceLabel T Γ p (T.dual s) :=
    fun s => funext fun d => by
      unfold faceLabel
      split_ifs
      exacts [rfl, dual_vacuum T]
  unfold netPlaquette
  rw [conjTranspose_smul, conjTranspose_sum, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  congr 1
  refine Fintype.sum_equiv (Function.Involutive.toPerm T.dual T.dual_dual) _ _ fun s => ?_
  rw [conjTranspose_smul, conjTranspose_loopNet hΓ hdir hR, hdual, Complex.star_def,
    Complex.conj_ofReal]
  change _ = (T.qdim (T.dual s) : ℂ) • loopNet T Γ dir W gl (faceLabel T Γ p (T.dual s))
  rw [T.qdim_dual]

end LatticeConjectures.LevinWenNet
