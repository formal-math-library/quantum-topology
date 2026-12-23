import Canon.Lemmas.LatticeConjectures.LevinWen.General.VertexFactor
import Canon.Lemmas.LatticeConjectures.LevinWen.General.NetSupport

/-!
# The product of two string operators on a region

Two string operators on one region, one after the other, are a sum of single string operators: at
each corner the two labels fuse into a channel, along the glued edges the changes of variables at
the two ends cancel and leave one channel, and on the free darts the changes of variables stay as
coefficients.

## Main definitions

* `LatticeConjectures.LevinWenNet.vacuumChannel`: the channel of two vacuum strings.
* `LatticeConjectures.LevinWenNet.channelLabellings`: the channels that two labellings can have.
* `LatticeConjectures.LevinWenNet.freeBonds`: the bonds on the free darts.

## Main results

* `LatticeConjectures.LevinWenNet.net_mul_net`: the product of two string operators.
* `LatticeConjectures.LevinWenNet.net_congr`: what a string operator reads.
-/

-- the sums over bonds need a larger search for instances
set_option synthInstance.maxSize 1024

namespace LatticeConjectures.LevinWenNet

open FusionTheory CombinatorialMapB

universe u

section Sums

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]

/-- A sum over the families that agree with a given one outside a set of indices, of a product
over the set, is the product of the sums. -/
theorem sum_agree_prod {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (W : Finset ι) (y : ∀ i, X i) (f : ∀ i, X i → R) :
    (∑ z : ∀ i, X i, if ∀ i, i ∉ W → z i = y i then ∏ i ∈ W, f i (z i) else 0) =
      ∏ i ∈ W, ∑ x, f i x := by
  have h : ∀ z : ∀ i, X i, (if ∀ i, i ∉ W → z i = y i then ∏ i ∈ W, f i (z i) else 0) =
      ∏ i, if i ∈ W then f i (z i) else if z i = y i then 1 else 0 := by
    intro z
    split_ifs with hz
    · rw [← Finset.prod_subset (Finset.subset_univ W)
        fun i _ hi => by rw [if_neg hi, if_pos (hz i hi)]]
      exact Finset.prod_congr rfl fun i hi => (if_pos hi).symm
    · simp only [not_forall] at hz
      obtain ⟨i, hi, hne⟩ := hz
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg hi, if_neg hne])).symm
  rw [Fintype.sum_congr _ _ h, ← Fintype.prod_sum
    (f := fun i x => if i ∈ W then f i x else if x = y i then 1 else 0),
    ← Finset.prod_subset (Finset.subset_univ W) fun i _ hi => by simp [hi]]
  exact Finset.prod_congr rfl fun i hi => by simp [hi]

end Sums

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] {T : FusionTheory M} {Γ : CombinatorialMapB D V E F} {dir : E → D}

/-- A sum over the fillings of the glued darts, equal at the two ends of each edge, of a product
over the glued darts is a product over the glued edges. -/
theorem sum_glued {β R : Type*} [Fintype β] [DecidableEq β] [CommSemiring R]
    (hdir : ∀ e, Γ.edge (dir e) = e) {gl : Finset D} (hfl : ∀ d ∈ gl, Γ.flip d ∈ gl)
    (β₀ : D → β) (f : D → β → R) :
    (∑ g : D → β,
        if (∀ d ∈ gl, g (Γ.flip d) = g d) ∧ ∀ d, d ∉ gl → g d = β₀ d then
          ∏ d ∈ gl, f d (g d) else 0) =
      ∏ d ∈ gl.filter (fun d => dir (Γ.edge d) = d), ∑ x, f d x * f (Γ.flip d) x := by
  classical
  set P := gl.filter (fun d => dir (Γ.edge d) = d) with hP
  have hor : ∀ d, dir (Γ.edge d) = d ∨ dir (Γ.edge d) = Γ.flip d := fun d =>
    (Γ.edge_eq_iff d (dir (Γ.edge d))).1 (hdir (Γ.edge d)).symm
  have hmem : ∀ d, d ∈ P ↔ d ∈ gl ∧ dir (Γ.edge d) = d := fun d => Finset.mem_filter
  have hone : ∀ d, d ∈ P → Γ.flip d ∉ P := fun d hd hd' => by
    have h := ((hmem _).1 hd').2
    rw [edge_flip_apply, ((hmem _).1 hd).2] at h
    exact Γ.flip_ne d h.symm
  have hcover : ∀ d ∈ gl, d ∈ P ∨ Γ.flip d ∈ P := fun d hd => (hor d).imp
    (fun h => (hmem _).2 ⟨hd, h⟩)
    fun h => (hmem _).2 ⟨hfl d hd, by rw [edge_flip_apply, h]⟩
  have hgl : ∀ d, d ∈ P ∨ Γ.flip d ∈ P → d ∈ gl := fun d h => h.elim
    (fun h => ((hmem _).1 h).1) fun h => Γ.flip_flip d ▸ hfl _ ((hmem _).1 h).1
  have hsplit : ∀ φ : D → R, ∏ d ∈ gl, φ d = ∏ d ∈ P, φ d * φ (Γ.flip d) := by
    intro φ
    rw [Finset.prod_mul_distrib, ← Finset.prod_filter_mul_prod_filter_not gl
      (fun d => dir (Γ.edge d) = d), ← hP]
    congr 1
    refine Finset.prod_nbij' (fun d => Γ.flip d) (fun d => Γ.flip d) ?_ ?_
      (fun d _ => Γ.flip_flip d) (fun d _ => Γ.flip_flip d) (fun d _ => by rw [Γ.flip_flip])
    · intro d hd
      obtain ⟨hd, hne⟩ := Finset.mem_filter.1 hd
      exact (hcover d hd).resolve_left fun h => hne ((hmem _).1 h).2
    · intro d hd
      refine Finset.mem_filter.2 ⟨hfl d ((hmem _).1 hd).1, fun h => hone d hd ?_⟩
      exact (hmem _).2 ⟨hfl d ((hmem _).1 hd).1, h⟩
  rw [← Finset.sum_filter]
  simp only [hsplit]
  rw [← Finset.prod_coe_sort P (fun d => ∑ x, f d x * f (Γ.flip d) x), Fintype.prod_sum]
  refine Finset.sum_nbij' (fun g x => g x.1)
    (fun h d => if hd : d ∈ P then h ⟨d, hd⟩
      else if hd' : Γ.flip d ∈ P then h ⟨Γ.flip d, hd'⟩ else β₀ d) ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ => Finset.mem_univ _
  · intro h _
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun d hd => ?_, fun d hd => ?_⟩ <;>
      dsimp only
    · rcases hcover d hd with h₁ | h₁
      · rw [dif_neg (hone d h₁), dif_pos h₁, dif_pos (by rwa [Γ.flip_flip])]
        exact congrArg h (Subtype.ext (Γ.flip_flip d))
      · rw [dif_pos h₁, dif_neg (fun h₂ => hone d h₂ h₁), dif_pos h₁]
    · rw [dif_neg fun h₁ => hd (hgl d (Or.inl h₁)), dif_neg fun h₁ => hd (hgl d (Or.inr h₁))]
  · intro g hg
    obtain ⟨-, hsym, hoff⟩ := Finset.mem_filter.1 hg
    funext d
    dsimp only
    split_ifs with h₁ h₂
    · rfl
    · exact hsym d (hgl d (Or.inr h₂))
    · exact (hoff d fun hd => (hcover d hd).elim h₁ h₂).symm
  · intro h _
    funext x
    simp [x.2]
  · intro g hg
    obtain ⟨-, hsym, -⟩ := Finset.mem_filter.1 hg
    rw [← Finset.prod_coe_sort P]
    exact Finset.prod_congr rfl fun x _ => by rw [hsym _ (hgl _ (Or.inl x.2))]

/-- The vertex factor at a root reads only the darts at its vertex. -/
theorem rootMatrix_congr {σ σ' : D → M} {g g' : D → Bond T} {r : D}
    (hσ : ∀ d, Γ.vert d = Γ.vert r → σ d = σ' d) (hg : ∀ d, Γ.vert d = Γ.vert r → g d = g' d) :
    rootMatrix T Γ dir σ g r = rootMatrix T Γ dir σ' g' r := by
  obtain ⟨h1, h2⟩ := vert_legs (Γ := Γ) (dir := dir) r
  simp only [rootMatrix, cornerLabels, hσ r rfl, hσ _ h1, hσ _ h2, hg r rfl, hg _ h1, hg _ h2]

variable (T Γ)

/-- The channel of two vacuum strings. -/
def vacuumChannel : State T :=
  ⟨T.one, T.one, T.one, T.unitL T.one⟩

variable [DecidableEq V]

/-- The channels of the strings `σ` and `τ` on a region: at each corner of the region one channel
of the two labels, the same at both ends of a glued edge, and outside the region the vacuum. -/
def channelLabellings (W : Finset V) (gl : Finset D) (σ τ : D → M) : Finset (D → State T) :=
  haveI : DecidablePred fun i : D → State T => IsStringLabelling Γ gl i := fun i => by
    unfold IsStringLabelling
    infer_instance
  Finset.univ.filter fun i => (∀ d, Γ.vert d ∈ W → IsChannel T (σ d) (τ d) (i d)) ∧
    (∀ d, Γ.vert d ∉ W → i d = vacuumChannel T) ∧ IsStringLabelling Γ gl i

/-- The bonds on the free darts of a region, vacuum bonds elsewhere. -/
def freeBonds (W : Finset V) (gl : Finset D) : Finset (D → Bond T) :=
  Finset.univ.filter fun μ => ∀ d, d ∉ freeDarts Γ W gl → μ d = unitBond T T.one

variable {T Γ}

/-- Membership in `channelLabellings`. -/
theorem mem_channelLabellings {W : Finset V} {gl : Finset D} {σ τ : D → M} {i : D → State T} :
    i ∈ channelLabellings T Γ W gl σ τ ↔
      (∀ d, Γ.vert d ∈ W → IsChannel T (σ d) (τ d) (i d)) ∧
        (∀ d, Γ.vert d ∉ W → i d = vacuumChannel T) ∧ IsStringLabelling Γ gl i := by
  simp [channelLabellings]

/-- The darts at the vertices of a region are the glued and the free ones. -/
theorem prod_region_darts {R : Type*} [CommMonoid R] {W : Finset V} {gl : Finset D}
    (hR : IsRegion Γ W gl) (φ : D → R) :
    ∏ v ∈ W, ∏ d : {d // Γ.vert d = v}, φ d.1 =
      (∏ d ∈ freeDarts Γ W gl, φ d) * ∏ d ∈ gl, φ d := by
  have h1 : ∀ v ∈ W, ∏ d : {d // Γ.vert d = v}, φ d.1 =
      ∏ d ∈ Finset.univ.filter (fun d => Γ.vert d = v), φ d := fun v _ =>
    (Finset.prod_subtype _ (fun d => by simp) φ).symm
  have hdisj : Disjoint (freeDarts Γ W gl) gl :=
    Finset.disjoint_left.2 fun d hd => ((Finset.mem_filter.1 hd).2).2
  rw [Finset.prod_congr rfl h1, ← Finset.prod_union hdisj,
    ← Finset.prod_fiberwise_of_maps_to (g := Γ.vert) (t := W) (f := φ)]
  · refine Finset.prod_congr rfl fun v hv => Finset.prod_congr ?_ fun _ _ => rfl
    ext d
    simp only [Finset.mem_filter, Finset.mem_union, freeDarts, Finset.mem_univ, true_and]
    refine ⟨fun hd => ⟨?_, hd⟩, And.right⟩
    by_cases hg : d ∈ gl
    exacts [Or.inr hg, Or.inl ⟨hd ▸ hv, hg⟩]
  · intro d hd
    rcases Finset.mem_union.1 hd with h | h
    exacts [((Finset.mem_filter.1 h).2).1, hR.vert_mem d h]

variable [Fintype V]

/-- An entry of a string operator, with one vertex factor for each vertex of the region. -/
theorem net_apply {ρ : V → D} (hρ : ∀ v, Γ.vert (ρ v) = v ∧ Γ.IsRoot dir (ρ v))
    (huniq : ∀ r, Γ.IsRoot dir r → ρ (Γ.vert r) = r) (W : Finset V) (gl : Finset D) (σ : D → M)
    (β : D → Bond T) (y' y : V → State T) :
    net T Γ dir W gl σ β y' y =
      if ∀ v, v ∉ W → y' v = y v then
        ∑ g : D → Bond T,
          if (∀ d ∈ gl, g (Γ.flip d) = g d) ∧ ∀ d, d ∉ gl → g d = β d then
            ∏ v ∈ W, rootMatrix T Γ dir σ g (ρ v) (y' v) (y v)
          else 0
      else 0 := by
  simp only [net, Matrix.of_apply]
  refine ite_congr rfl (fun _ => Finset.sum_congr rfl fun g _ => ite_congr rfl (fun _ => ?_)
    fun _ => rfl) fun _ => rfl
  refine Finset.prod_nbij' Γ.vert ρ ?_ ?_ ?_ ?_ ?_
  · exact fun r hr => (Finset.mem_filter.1 hr).2.2
  · exact fun v hv => Finset.mem_filter.2
      ⟨Finset.mem_univ _, (hρ v).2, (hρ v).1.symm ▸ hv⟩
  · exact fun r hr => huniq r (Finset.mem_filter.1 hr).2.1
  · exact fun v _ => (hρ v).1
  · exact fun r hr => by rw [huniq r (Finset.mem_filter.1 hr).2.1]

omit [DecidableEq D] [Fintype V] [DecidableEq V] in
/-- A choice of the root of each vertex. -/
theorem exists_rootAt (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) :
    ∃ ρ : V → D, (∀ v, Γ.vert (ρ v) = v ∧ Γ.IsRoot dir (ρ v)) ∧
      ∀ r, Γ.IsRoot dir r → ρ (Γ.vert r) = r := by
  choose ρ hρ huniq using fun v => hdir.existsUnique_isRoot hΓ v
  exact ⟨ρ, hρ, fun r hr => (huniq _ r ⟨rfl, hr⟩).symm⟩

variable {K : Bond T → Bond T → State T → State T → Bond T → ℂ}

omit [Fintype V] [DecidableEq V] in
/-- The changes of variables at the glued edges cancel against a non-zero vertex factor of the
channels: what is left is that both ends of each glued edge agree. -/
theorem sum_dartGauge_glued (hK : IsBondGauge T K) (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir) {W : Finset V} {gl : Finset D} (hR : IsRegion Γ W gl)
    {β β' : D → Bond T} {i : D → State T} {m : D → Bond T} {y' y : V → State T} {ρ : V → D}
    (hρ : ∀ v, Γ.vert (ρ v) = v ∧ Γ.IsRoot dir (ρ v))
    (hne : ∏ v ∈ W, rootMatrix T Γ dir (fun d => (i d).2.2.1) m (ρ v) (y' v) (y v) ≠ 0) :
    (∑ g : D → Bond T, ∑ g' : D → Bond T,
      if ((∀ d ∈ gl, g (Γ.flip d) = g d) ∧ ∀ d, d ∉ gl → g d = β d) ∧
          ((∀ d ∈ gl, g' (Γ.flip d) = g' d) ∧ ∀ d, d ∉ gl → g' d = β' d) then
        ∏ d ∈ gl, dartGauge T Γ dir K d i (g d) (g' d) (m d) else 0) =
      if (∀ d ∈ gl, m (Γ.flip d) = m d) ∧ ∀ d ∈ gl, i (Γ.rot.symm (Γ.flip d)) = i d
        then 1 else 0 := by
  have hpair := sum_glued hdir.1 hR.flip_mem (fun d => (β d, β' d))
    (fun d (x : Bond T × Bond T) => dartGauge T Γ dir K d i x.1 x.2 (m d))
  rw [← Fintype.sum_prod_type', ← (Equiv.arrowProdEquivProdArrow D (fun _ => Bond T)
    fun _ => Bond T).sum_comp]
  refine ((Finset.sum_congr rfl fun g _ => ?_).trans hpair).trans ?_
  · refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
    simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk, Prod.ext_iff]
    grind
  have hfit : ∀ d, Γ.vert d ∈ W → (m d).1.1 = (i (leftCorner Γ dir d)).2.2.1 ∧
      (m d).2.2.1 = T.dual (i (rightCorner Γ dir d)).2.2.1 ∧ (m d).1.2.2.1 = (m d).2.1 := by
    intro d hd
    have h := Finset.prod_ne_zero_iff.1 hne _ hd
    obtain ⟨hv, hr⟩ := hρ (Γ.vert d)
    obtain ⟨f1, f2, -, f4, -⟩ := bondFits_of_rootMatrix_ne_zero hdir hΓ hr h hv.symm
    exact ⟨f1, f2, f4⟩
  have hedge : ∀ d ∈ gl.filter (fun d => dir (Γ.edge d) = d),
      (∑ x : Bond T × Bond T, dartGauge T Γ dir K d i x.1 x.2 (m d) *
        dartGauge T Γ dir K (Γ.flip d) i x.1 x.2 (m (Γ.flip d))) =
      if i d = i (Γ.rot.symm (Γ.flip d)) ∧ i (Γ.rot.symm d) = i (Γ.flip d) ∧
        m d = m (Γ.flip d) then 1 else 0 := by
    intro d hd
    obtain ⟨hd, hout⟩ := Finset.mem_filter.1 hd
    have hin : dir (Γ.edge (Γ.flip d)) ≠ Γ.flip d := by
      rw [edge_flip_apply, hout]
      exact (Γ.flip_ne d).symm
    obtain ⟨a1, a2, a3⟩ := hfit d (hR.vert_mem d hd)
    obtain ⟨b1, b2, b3⟩ := hfit _ (hR.vert_mem _ (hR.flip_mem d hd))
    rw [leftCorner, if_pos hout] at a1
    rw [rightCorner, if_pos hout] at a2
    rw [leftCorner, if_neg hin] at b1
    rw [rightCorner, if_neg hin] at b2
    simp only [dartGauge, if_pos hout, if_neg hin]
    rw [Fintype.sum_prod_type]
    exact hK.orthonormal _ _ _ _ _ _ ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
  rw [Finset.prod_congr rfl hedge]
  by_cases hc : (∀ d ∈ gl, m (Γ.flip d) = m d) ∧ ∀ d ∈ gl, i (Γ.rot.symm (Γ.flip d)) = i d
  · rw [if_pos hc]
    refine Finset.prod_eq_one fun d hd => if_pos ?_
    obtain ⟨hd, -⟩ := Finset.mem_filter.1 hd
    have h' := hc.2 _ (hR.flip_mem d hd)
    rw [Γ.flip_flip] at h'
    exact ⟨(hc.2 d hd).symm, h', (hc.1 d hd).symm⟩
  · rw [if_neg hc]
    by_contra hprod
    have h : ∀ d ∈ gl.filter (fun d => dir (Γ.edge d) = d), i d = i (Γ.rot.symm (Γ.flip d)) ∧
        i (Γ.rot.symm d) = i (Γ.flip d) ∧ m d = m (Γ.flip d) := fun d hd =>
      (ite_ne_right_iff.1 (Finset.prod_ne_zero_iff.1 hprod d hd)).1
    have hor : ∀ d, dir (Γ.edge d) = d ∨ dir (Γ.edge d) = Γ.flip d := fun d =>
      (Γ.edge_eq_iff d (dir (Γ.edge d))).1 (hdir.1 (Γ.edge d)).symm
    have hback : ∀ d ∈ gl, dir (Γ.edge d) = Γ.flip d →
        i (Γ.rot.symm (Γ.flip d)) = i d ∧ m (Γ.flip d) = m d := fun d hd ho => by
      have := h _ (Finset.mem_filter.2 ⟨hR.flip_mem d hd, by rw [edge_flip_apply, ho]⟩)
      rw [Γ.flip_flip] at this
      exact this.2
    refine hc ⟨fun d hd => ?_, fun d hd => ?_⟩
    · exact (hor d).elim (fun ho => (h d (Finset.mem_filter.2 ⟨hd, ho⟩)).2.2.symm)
        fun ho => (hback d hd ho).2
    · exact (hor d).elim (fun ho => (h d (Finset.mem_filter.2 ⟨hd, ho⟩)).1.symm)
        fun ho => (hback d hd ho).1

omit [Fintype V] in
/-- Among the bonds at the free darts exactly one glues to a family of bonds, if any does: the
family on the free darts. -/
theorem sum_freeBonds_ite {W : Finset V} {gl : Finset D} (hR : IsRegion Γ W gl)
    (f : (D → Bond T) → ℂ)
    (hf : ∀ μ μ', (∀ d ∈ freeDarts Γ W gl, μ d = μ' d) → f μ = f μ') (m : D → Bond T) (X : ℂ) :
    (∑ μ ∈ freeBonds T Γ W gl,
      f μ * if (∀ d ∈ gl, m (Γ.flip d) = m d) ∧ ∀ d, d ∉ gl → m d = μ d then X else 0) =
      if (∀ d, Γ.vert d ∉ W → m d = unitBond T T.one) ∧ ∀ d ∈ gl, m (Γ.flip d) = m d then
        f m * X else 0 := by
  by_cases hm : (∀ d, Γ.vert d ∉ W → m d = unitBond T T.one) ∧ ∀ d ∈ gl, m (Γ.flip d) = m d
  · rw [if_pos hm]
    refine (Finset.sum_eq_single_of_mem
      (fun d => if d ∈ freeDarts Γ W gl then m d else unitBond T T.one)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun d hd => if_neg hd⟩) ?_).trans ?_
    rotate_left
    · rw [hf _ m fun d hd => if_pos hd, if_pos]
      refine ⟨hm.2, fun d hd => ?_⟩
      dsimp only
      split_ifs with h
      · rfl
      · exact hm.1 d fun hw => h (Finset.mem_filter.2 ⟨Finset.mem_univ _, hw, hd⟩)
    · intro μ hμ hne
      rw [if_neg, mul_zero]
      rintro ⟨-, hμ'⟩
      refine hne (funext fun d => ?_)
      split_ifs with h
      · exact (hμ' d (Finset.mem_filter.1 h).2.2).symm
      · exact (Finset.mem_filter.1 hμ).2 d h
  · rw [if_neg hm]
    refine Finset.sum_eq_zero fun μ hμ => ?_
    rw [if_neg, mul_zero]
    rintro ⟨hsym, hoff⟩
    refine hm ⟨fun d hd => ?_, hsym⟩
    rw [hoff d fun hg => hd (hR.vert_mem d hg)]
    exact (Finset.mem_filter.1 hμ).2 d fun h => hd (Finset.mem_filter.1 h).2.1

/-- The product of the vertex factors of two labellings on a region is a sum, over the families
of channels and bonds at the darts that are vacuum outside the region, of the changes of
variables at the darts of the region times the vertex factors of the channels. -/
theorem prod_rootMatrix_mul (hK : IsBondGauge T K) (hΓ : Γ.IsTrivalent) {W : Finset V}
    {gl : Finset D} (hR : IsRegion Γ W gl) {ρ : V → D}
    (hρ : ∀ v, Γ.vert (ρ v) = v ∧ Γ.IsRoot dir (ρ v)) (σ τ : D → M) (g g' : D → Bond T)
    (y' y : V → State T) :
    ∏ v ∈ W, (rootMatrix T Γ dir σ g (ρ v) * rootMatrix T Γ dir τ g' (ρ v)) (y' v) (y v) =
      ∑ z : D → State T × Bond T,
        if (∀ d, Γ.vert d ∉ W → z d = (vacuumChannel T, unitBond T T.one)) ∧
            ∀ d, Γ.vert d ∈ W → IsChannel T (σ d) (τ d) (z d).1 then
          ((∏ d ∈ freeDarts Γ W gl,
              dartGauge T Γ dir K d (fun x => (z x).1) (g d) (g' d) (z d).2) *
            ∏ d ∈ gl, dartGauge T Γ dir K d (fun x => (z x).1) (g d) (g' d) (z d).2) *
          ∏ v ∈ W,
            rootMatrix T Γ dir (fun d => (z d).1.2.2.1) (fun d => (z d).2) (ρ v) (y' v) (y v)
        else 0 := by
  classical
  let p₀ : State T × Bond T := (vacuumChannel T, unitBond T T.one)
  let restr : (D → State T × Bond T) ≃ ∀ v : V, {d // Γ.vert d = v} → State T × Bond T :=
    { toFun := fun z v d => z d.1
      invFun := fun Z d => Z (Γ.vert d) ⟨d, rfl⟩
      left_inv := fun z => rfl
      right_inv := fun Z => by
        funext v ⟨d, hd⟩
        subst hd
        rfl }
  have hmul := fun v => rootMatrix_mul_rootMatrix hK hΓ (hρ v).2 (hρ v).1 σ τ g g'
    (fun Z x => if h : Γ.vert x = v then Z ⟨x, h⟩ else p₀) fun Z x h => dif_pos h
  simp only [hmul, Matrix.sum_apply]
  rw [← sum_agree_prod W (fun v (_ : {d // Γ.vert d = v}) => p₀), ← restr.sum_comp]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hloc : ∀ v, ∀ x, Γ.vert x = v →
      (if h : Γ.vert x = v then restr z v ⟨x, h⟩ else p₀) = z x := fun v x h => dif_pos h
  by_cases hz : (∀ d, Γ.vert d ∉ W → z d = p₀) ∧
      ∀ d, Γ.vert d ∈ W → IsChannel T (σ d) (τ d) (z d).1
  · rw [if_pos hz, if_pos]
    swap
    · exact fun v hv => funext fun ⟨d, hd⟩ => hz.1 d (hd ▸ hv)
    rw [← prod_region_darts hR
        (fun d => dartGauge T Γ dir K d (fun x => (z x).1) (g d) (g' d) (z d).2),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v hv => ?_
    have hall : ∀ d : {d // Γ.vert d = v}, IsChannel T (σ d.1) (τ d.1) (restr z v d).1 :=
      fun d => hz.2 d.1 (d.2.symm ▸ hv)
    simp only [if_pos hall, Matrix.smul_apply, smul_eq_mul]
    congr 1
    · refine Finset.prod_congr rfl fun d _ => ?_
      have hsymm : Γ.vert (Γ.rot.symm d.1) = v :=
        (vert_rot_apply Γ (Γ.rot.symm d.1)).symm.trans (by rw [Equiv.apply_symm_apply]; exact d.2)
      simp only [dartGauge, hloc v _ d.2, hloc v _ hsymm]
      rfl
    · exact congrFun (congrFun (rootMatrix_congr
        (fun d hd => by rw [hloc v d (hd.trans (hρ v).1)])
        (fun d hd => by rw [hloc v d (hd.trans (hρ v).1)])) _) _
  · rw [if_neg hz]
    by_cases hdef : ∀ v, v ∉ W → restr z v = fun _ => p₀
    · rw [if_pos hdef]
      have : ¬ ∀ d, Γ.vert d ∈ W → IsChannel T (σ d) (τ d) (z d).1 := fun h => hz
        ⟨fun d hd => congrFun (hdef (Γ.vert d) hd) ⟨d, rfl⟩, h⟩
      simp only [not_forall] at this
      obtain ⟨d, hd, hch⟩ := this
      refine Finset.prod_eq_zero hd ?_
      rw [if_neg fun h => hch (h ⟨d, rfl⟩), Matrix.zero_apply]
    · rw [if_neg hdef]

omit [Fintype V] in
open scoped Classical in
/-- For one family of channels, the sum over the two fillings of the glued darts leaves the
changes of variables at the free darts, if the two ends of every glued edge agree. -/
theorem sum_fillings_dartGauge (hK : IsBondGauge T K) (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir) {W : Finset V} {gl : Finset D} (hR : IsRegion Γ W gl) {ρ : V → D}
    (hρ : ∀ v, Γ.vert (ρ v) = v ∧ Γ.IsRoot dir (ρ v)) (β β' : D → Bond T) (y' y : V → State T)
    (z : D → State T × Bond T) (P : Prop) :
    (∑ g : D → Bond T, ∑ g' : D → Bond T,
      if ((∀ d ∈ gl, g (Γ.flip d) = g d) ∧ ∀ d, d ∉ gl → g d = β d) ∧
          ((∀ d ∈ gl, g' (Γ.flip d) = g' d) ∧ ∀ d, d ∉ gl → g' d = β' d) then
        (if P then ((∏ d ∈ freeDarts Γ W gl,
            dartGauge T Γ dir K d (fun x => (z x).1) (g d) (g' d) (z d).2) *
          ∏ d ∈ gl, dartGauge T Γ dir K d (fun x => (z x).1) (g d) (g' d) (z d).2) *
          ∏ v ∈ W,
            rootMatrix T Γ dir (fun d => (z d).1.2.2.1) (fun d => (z d).2) (ρ v) (y' v) (y v)
          else 0)
      else 0) =
    if P ∧ (∀ d ∈ gl, (z (Γ.flip d)).2 = (z d).2) ∧
        IsStringLabelling Γ gl (fun d => (z d).1) then
      (∏ d ∈ freeDarts Γ W gl, dartGauge T Γ dir K d (fun x => (z x).1) (β d) (β' d) (z d).2) *
        ∏ v ∈ W, rootMatrix T Γ dir (fun d => (z d).1.2.2.1) (fun d => (z d).2) (ρ v) (y' v) (y v)
    else 0 := by
  classical
  let G : D → Bond T → Bond T → ℂ := fun d p q =>
    dartGauge T Γ dir K d (fun x => (z x).1) p q (z d).2
  by_cases hP : P
  swap
  · simp [hP]
  simp only [if_pos hP]
  generalize hout :
    ∏ v ∈ W, rootMatrix T Γ dir (fun d => (z d).1.2.2.1) (fun d => (z d).2) (ρ v) (y' v) (y v) = X
  rcases eq_or_ne X 0 with rfl | hne
  · simp
  have hfree : ∀ g g' : D → Bond T,
      (if ((∀ d ∈ gl, g (Γ.flip d) = g d) ∧ ∀ d, d ∉ gl → g d = β d) ∧
            ((∀ d ∈ gl, g' (Γ.flip d) = g' d) ∧ ∀ d, d ∉ gl → g' d = β' d) then
          ((∏ d ∈ freeDarts Γ W gl, G d (g d) (g' d)) * ∏ d ∈ gl, G d (g d) (g' d)) * X
        else 0) =
      ((∏ d ∈ freeDarts Γ W gl, G d (β d) (β' d)) * X) *
        if ((∀ d ∈ gl, g (Γ.flip d) = g d) ∧ ∀ d, d ∉ gl → g d = β d) ∧
            ((∀ d ∈ gl, g' (Γ.flip d) = g' d) ∧ ∀ d, d ∉ gl → g' d = β' d) then
          ∏ d ∈ gl, G d (g d) (g' d) else 0 := by
    intro g g'
    split_ifs with h
    · rw [Finset.prod_congr rfl (g := fun d => G d (β d) (β' d)) fun d hd => ?_]
      · ring
      · rw [h.1.2 d (Finset.mem_filter.1 hd).2.2, h.2.2 d (Finset.mem_filter.1 hd).2.2]
    · rw [mul_zero]
  refine (Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun g' _ => hfree g g').trans ?_
  rw [← hout] at hne
  simp only [G, ← Finset.mul_sum, sum_dartGauge_glued hK hΓ hdir hR hρ hne]
  simp [hP, IsStringLabelling, mul_ite]

omit [Fintype D] [DecidableEq D] in
/-- The product of two operators that are, outside a region, the identity and, on it, sums of
products of matrices at its vertices. -/
theorem sum_regionOps_mul {X : Type*} [Fintype X] {W : Finset V} {y'' y : V → State T}
    (hoff : ∀ v, v ∉ W → y'' v = y v) (P Q : X → Prop) [DecidablePred P] [DecidablePred Q]
    (A B : X → V → Matrix (State T) (State T) ℂ) :
    (∑ y' : V → State T,
      (if ∀ v, v ∉ W → y'' v = y' v then
        ∑ g, if P g then ∏ v ∈ W, A g v (y'' v) (y' v) else 0 else 0) *
      if ∀ v, v ∉ W → y' v = y v then
        ∑ g, if Q g then ∏ v ∈ W, B g v (y' v) (y v) else 0 else 0) =
    ∑ g, ∑ g', if P g ∧ Q g' then ∏ v ∈ W, (A g v * B g' v) (y'' v) (y v) else 0 := by
  simp only [Matrix.mul_apply, ← sum_agree_prod W y]
  rw [Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun g' _ => Finset.ite_sum_zero _ _ _,
    Finset.sum_congr rfl fun g _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => ?_
  by_cases h : ∀ v, v ∉ W → y' v = y v
  · rw [if_pos h, if_pos fun v hv => (hoff v hv).trans (h v hv).symm, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun g' _ => ?_
    rw [if_pos h, ite_zero_mul_ite_zero, Finset.prod_mul_distrib]
  · simp [h]

/-- **The product of two string operators** on a region is a sum of single ones, over the
channels at the corners and the bonds at the free darts, weighted with the changes of variables
at the free darts. -/
theorem net_mul_net (hK : IsBondGauge T K) (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir)
    {W : Finset V} {gl : Finset D} (hR : IsRegion Γ W gl) (σ τ : D → M) (β β' : D → Bond T) :
    net T Γ dir W gl σ β * net T Γ dir W gl τ β' =
      ∑ i ∈ channelLabellings T Γ W gl σ τ, ∑ μ ∈ freeBonds T Γ W gl,
        (∏ d ∈ freeDarts Γ W gl, dartGauge T Γ dir K d i (β d) (β' d) (μ d)) •
          net T Γ dir W gl (fun d => (i d).2.2.1) μ := by
  classical
  obtain ⟨ρ, hρ, huniq⟩ := exists_rootAt hΓ hdir
  ext y'' y
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    net_apply hρ huniq]
  by_cases hoff : ∀ v, v ∉ W → y'' v = y v
  swap
  · simp only [if_neg hoff, mul_zero, Finset.sum_const_zero]
    refine Finset.sum_eq_zero fun y' _ => ?_
    by_cases h1 : ∀ v, v ∉ W → y' v = y v
    · rw [if_neg (fun h2 : ∀ v, v ∉ W → y'' v = y' v =>
        hoff fun v hv => (h2 v hv).trans (h1 v hv)), zero_mul]
    · rw [if_neg h1, mul_zero]
  simp only [if_pos hoff]
  refine (sum_regionOps_mul hoff _ _ _ _).trans ?_
  simp only [prod_rootMatrix_mul hK hΓ hR hρ, Finset.ite_sum_zero]
  rw [Finset.sum_congr rfl fun g _ => Finset.sum_comm, Finset.sum_comm]
  refine (Finset.sum_congr rfl (g := fun z : D → State T × Bond T =>
    if ((∀ d, Γ.vert d ∉ W → z d = (vacuumChannel T, unitBond T T.one)) ∧
          ∀ d, Γ.vert d ∈ W → IsChannel T (σ d) (τ d) (z d).1) ∧
        (∀ d ∈ gl, (z (Γ.flip d)).2 = (z d).2) ∧ IsStringLabelling Γ gl (fun d => (z d).1) then
      (∏ d ∈ freeDarts Γ W gl, dartGauge T Γ dir K d (fun x => (z x).1) (β d) (β' d) (z d).2) *
        ∏ v ∈ W,
          rootMatrix T Γ dir (fun d => (z d).1.2.2.1) (fun d => (z d).2) (ρ v) (y'' v) (y v)
    else 0) fun z _ => ?_).trans ?_
  · convert sum_fillings_dartGauge hK hΓ hdir hR hρ β β' y'' y z _
  -- the bonds of the free darts and of the glued darts as one family
  rw [← (Equiv.arrowProdEquivProdArrow D (fun _ => State T) fun _ => Bond T).symm.sum_comp,
    Fintype.sum_prod_type, channelLabellings, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : (∀ d, Γ.vert d ∈ W → IsChannel T (σ d) (τ d) (i d)) ∧
      (∀ d, Γ.vert d ∉ W → i d = vacuumChannel T) ∧ IsStringLabelling Γ gl i
  swap
  · rw [if_neg hi]
    refine Finset.sum_eq_zero fun m _ => if_neg fun h => hi ⟨h.1.2, fun d hd => ?_, h.2.2⟩
    exact congrArg Prod.fst (h.1.1 d hd)
  rw [if_pos hi]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  refine Eq.trans ?_ (sum_freeBonds_ite hR _ (fun μ μ' h => ?_) m _).symm
  · refine if_congr ⟨fun h => ⟨fun d hd => congrArg Prod.snd (h.1.1 d hd), h.2.1⟩, fun h => ?_⟩
      rfl rfl
    exact ⟨⟨fun d hd => Prod.ext (hi.2.1 d hd) (h.1 d hd), hi.1⟩, h.2, hi.2.2⟩
  · exact Finset.prod_congr rfl fun d hd => by rw [h d hd]

/-- A string operator reads only the labels of the corners in its region and the bonds at its
free darts. -/
theorem net_congr (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) {W : Finset V} {gl : Finset D}
    (hR : IsRegion Γ W gl)
    {σ σ' : D → M} {β β' : D → Bond T} (hσ : ∀ d, Γ.vert d ∈ W → σ d = σ' d)
    (hβ : ∀ d ∈ freeDarts Γ W gl, β d = β' d) :
    net T Γ dir W gl σ β = net T Γ dir W gl σ' β' := by
  classical
  obtain ⟨ρ, hρ, huniq⟩ := exists_rootAt hΓ hdir
  ext y' y
  simp only [net_apply hρ huniq]
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun g d => if d ∈ gl then g d else β' d)
    (fun g d => if d ∈ gl then g d else β d) ?_ ?_ ?_ ?_ ?_
  pick_goal 5
  · intro g hg
    obtain ⟨-, -, hoff⟩ := Finset.mem_filter.1 hg
    refine Finset.prod_congr rfl fun v hv => congrFun (congrFun (rootMatrix_congr
      (fun d hd => hσ d (by rw [hd, (hρ v).1]; exact hv)) fun d hd => ?_) _) _
    split_ifs with hg'
    · rfl
    · rw [hoff d hg']
      exact hβ d (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hd, (hρ v).1]; exact hv, hg'⟩)
  all_goals
    intro g hg
    obtain ⟨-, hsym, hoff⟩ := Finset.mem_filter.1 hg
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun d hd => ?_, fun d hd => if_neg hd⟩
    dsimp only
    rw [if_pos hd, if_pos (hR.flip_mem d hd), hsym d hd]
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun d hd => ?_, fun d hd => if_neg hd⟩
    dsimp only
    rw [if_pos hd, if_pos (hR.flip_mem d hd), hsym d hd]
  · funext d
    dsimp only
    split_ifs with hd
    · rfl
    · exact (hoff d hd).symm
  · funext d
    dsimp only
    split_ifs with hd
    · rfl
    · exact (hoff d hd).symm

end LatticeConjectures.LevinWenNet
