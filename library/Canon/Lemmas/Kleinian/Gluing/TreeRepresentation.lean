/-
The representation that a solution of a gluing problem gives of a group acting on a tree.
-/
import Canon.Hyperbolic.CuspCompactification
import Canon.Hyperbolic.FiniteVolume
import Canon.Lemmas.GroupTheory.TreeCocycle
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Canon.Lemmas.Hyperbolic.SphereAction
import Canon.Lemmas.Kleinian.Gluing.Atoroidal
import Canon.Lemmas.Kleinian.Gluing.Combination
import Canon.Lemmas.Kleinian.Gluing.FrontierRigidity

/-!
# Representations from solutions of gluing problems

Let `W` act on a tree so that gluing data describe it: the vertex groups are the given groups, the
edges at a vertex are the translates of the discs of its group, and crossing an edge is the given
map between the discs.  A solution of the gluing problem then gives a representation of `W` by
isometries, conjugate on each vertex group to the deformed group.  The images of the discs form a
pairing along the tree, so the representation is faithful and discrete.

## Main definitions

* `Kleinian.Gluing.GluingData.IsTreeModel.IsComplete`: the model is the whole of the tree.

## Main results

* `Kleinian.Gluing.GluingData.IsTreeModel.exists_representation`
-/

open Set Topology Hyperbolic Function
open scoped MatrixGroups

noncomputable section

namespace Kleinian.Gluing

/-- The homeomorphism is the extension of the isometry. -/
@[simp] theorem coe_sphereHomeomorph (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    ⇑(sphereHomeomorph g) = sphereMap g := rfl

/-- The extension of a product maps a set as the composite does. -/
theorem image_sphereMap_mul (g h : UpperHalfSpace ≃ᵢ UpperHalfSpace) (U : Set (OnePoint ℂ)) :
    sphereMap (g * h) '' U = sphereMap g '' (sphereMap h '' U) := by
  rw [← image_comp]
  exact image_congr fun x _ => sphereMap_mul g h x

/-- An isometry which is trivial at infinity is trivial. -/
theorem eq_one_of_sphereMap_eq_self {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (h : ∀ w, sphereMap g w = w) : g = 1 := by
  have key : ∀ A : SL(2, ℂ), moebiusAtInfinity A (0 : ℂ) = (0 : ℂ) →
      moebiusAtInfinity A OnePoint.infty = OnePoint.infty →
      moebiusAtInfinity A (1 : ℂ) = (1 : ℂ) → moebius A = 1 := by
    intro A h0 hi h1
    have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
      have := A.det_coe
      rwa [Matrix.det_fin_two] at this
    have hc : A 1 0 = 0 := by
      by_contra hne
      simp [moebiusAtInfinity, OnePoint.smul_infty_eq_ite, hne] at hi
    have hd : A 1 1 ≠ 0 := fun h' => by simp [hc, h'] at hdet
    have hb : A 0 1 = 0 := by
      simpa [moebiusAtInfinity, OnePoint.smul_some_eq_ite, hd] using h0
    have ha : A 0 0 = A 1 1 := by
      simpa [moebiusAtInfinity, OnePoint.smul_some_eq_ite, hd, hb, hc, div_eq_one_iff_eq] using h1
    rw [moebius_eq_one_iff]
    rw [hc, mul_zero, sub_zero, ha] at hdet
    rcases mul_self_eq_one_iff.1 hdet with h' | h'
    · exact Or.inl (Subtype.ext (Matrix.ext fun i j => by
        fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, h']))
    · exact Or.inr (Subtype.ext (Matrix.ext fun i j => by
        fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, h']))
  obtain ⟨A, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection g
  · exact key A (by rw [← sphereMap_moebius, h]) (by rw [← sphereMap_moebius, h])
      (by rw [← sphereMap_moebius, h])
  · have hr : ∀ w : OnePoint ℂ, moebiusAtInfinity A (w.map (starRingEnd ℂ)) = w := fun w => by
      rw [← sphereMap_moebius, ← sphereMap_eq_of_tendsto (tendsto_reflection_idealNhds w),
        ← sphereMap_mul, h]
    have hA := key A (by simpa [OnePoint.map_some] using hr ((0 : ℂ) : OnePoint ℂ))
      (by simpa using hr OnePoint.infty)
      (by simpa [OnePoint.map_some] using hr ((1 : ℂ) : OnePoint ℂ))
    have := hr (Complex.I : OnePoint ℂ)
    rw [← sphereMap_moebius, hA, sphereMap_one, OnePoint.map_some, OnePoint.coe_eq_coe,
      Complex.conj_I] at this
    exact absurd (congrArg Complex.im this) (by norm_num)

namespace GluingData

variable {I J : Type*} {𝒢 : GluingData I J}

/-- A model of gluing data in a group acting on a tree is complete: the groups are the whole
stabilisers of their vertices, they and the discs represent all vertices and oriented edges up to
the group, each once, and translates of discs that are equal give one edge. -/
structure IsTreeModel.IsComplete {W V : Type*} [Group W] [MulAction W V] (𝒢 : GluingData I J)
    (T : SimpleGraph V) (ι : ∀ i, 𝒢.G i →* W) (t : J → W) (v : I → V) : Prop where
  /-- The groups are the stabilisers. -/
  exists_eq : ∀ i (w : W), w • v i = v i → ∃ g, ι i g = w
  /-- The representatives lie in different orbits. -/
  eq_of_smul_eq : ∀ i i' (w : W), w • v i = v i' → i = i'
  /-- Every vertex is a translate of a representative. -/
  exists_vert : ∀ x, ∃ i, ∃ w : W, w • v i = x
  /-- Every oriented edge is a translate of the edge of a disc. -/
  exists_edge : ∀ x y, T.Adj x y → ∃ j, ∃ w : W,
    w • v (𝒢.piece j) = x ∧ w • (t j)⁻¹ • v (𝒢.piece (𝒢.τ j)) = y
  /-- Equal translates of discs give one edge. -/
  smul_eq : ∀ j k (g : 𝒢.G (𝒢.piece j)), 𝒢.piece k = 𝒢.piece j →
    sphereMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' 𝒢.U k = 𝒢.U j →
      ι (𝒢.piece j) g • (t k)⁻¹ • v (𝒢.piece (𝒢.τ k)) = (t j)⁻¹ • v (𝒢.piece (𝒢.τ j))

namespace Solution

/-- The deformed groups are faithful images. -/
theorem ρ_injective (sol : 𝒢.Solution) (hv : 𝒢.IsValid) (i : I) : Injective (sol.ρ i) := by
  refine (injective_iff_map_eq_one _).2 fun g hg => Subtype.ext ?_
  have hfix : ∀ x ∈ (𝒢.domain i)ᶜ, sphereMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) x = x :=
    fun x hx => (sol.ψ i).injective <| by rw [sol.conj i g x hx, hg, sphereMap_one]
  by_cases hd : ∃ j, 𝒢.piece j = i
  · obtain ⟨j, rfl⟩ := hd
    have hU : IsJordanDisc (𝒢.U j) := hv.isJordanDisc j
    refine eq_one_of_fixes_frontier hU.isOpen hU.isConnected.nonempty hU.exterior_nonempty
      hU.exists_three_mem_frontier (fun x hx => hfix x (hv.frontier_subset j hx)) ?_
    refine (sol.ψ (𝒢.piece j)).injective.image_injective ?_
    rw [← sol.image_conj, hg, show sphereMap 1 = id from funext sphereMap_one, image_id]
  · refine eq_one_of_sphereMap_eq_self fun x => hfix x ?_
    simp only [domain, mem_compl_iff, mem_iUnion]
    rintro ⟨j, hj, -⟩
    exact hd ⟨j, hj⟩

end Solution

namespace IsTreeModel

variable {W V : Type*} [Group W] [MulAction W V] {T : SimpleGraph V} {ι : ∀ i, 𝒢.G i →* W}
  {t : J → W} {v : I → V} {N : Subgroup W} (sol : 𝒢.Solution)

open Classical in
/-- The deformed image of an element in the image of a group, and `1` elsewhere. -/
def loc (ι : ∀ i, 𝒢.G i →* W) (i : I) (w : W) : UpperHalfSpace ≃ᵢ UpperHalfSpace :=
  if h : ∃ g, ι i g = w then sol.ρ i h.choose else 1

variable {sol} (hM : 𝒢.IsTreeModel T ι t v N)
include hM

/-- On the image of a group it is the deformed image. -/
theorem loc_apply (i : I) (g : 𝒢.G i) : loc sol ι i (ι i g) = sol.ρ i g := by
  unfold loc
  rw [dif_pos ⟨g, rfl⟩]
  exact congrArg _ (hM.injective i (⟨g, rfl⟩ : ∃ g', ι i g' = ι i g).choose_spec)

/-- It is multiplicative on the stabiliser. -/
theorem loc_mul (hc : IsComplete 𝒢 T ι t v) {i : I} {u w : W} (hu : u • v i = v i)
    (hw : w • v i = v i) : loc sol ι i (u * w) = loc sol ι i u * loc sol ι i w := by
  obtain ⟨g, rfl⟩ := hc.exists_eq i u hu
  obtain ⟨g', rfl⟩ := hc.exists_eq i w hw
  rw [← map_mul, hM.loc_apply, hM.loc_apply, hM.loc_apply, map_mul]

/-- It takes `1` to `1`. -/
theorem loc_one (i : I) : loc sol ι i 1 = 1 := by
  rw [← map_one (ι i), hM.loc_apply, map_one]

/-- It is faithful on the stabiliser. -/
theorem loc_injective (hc : IsComplete 𝒢 T ι t v) (hv : 𝒢.IsValid) {i : I} {w : W}
    (hw : w • v i = v i)
    (h : loc sol ι i w = 1) : w = 1 := by
  obtain ⟨g, rfl⟩ := hc.exists_eq i w hw
  rw [hM.loc_apply, map_eq_one_iff _ (sol.ρ_injective hv i)] at h
  rw [h, map_one]

/-- An element of a group moves an edge to an edge as it moves the disc to the disc. -/
theorem smul_edge_iff (hc : IsComplete 𝒢 T ι t v) (j k : J) (g : 𝒢.G (𝒢.piece j))
    (hk : 𝒢.piece k = 𝒢.piece j) :
    ι (𝒢.piece j) g • (t j)⁻¹ • v (𝒢.piece (𝒢.τ j)) = (t k)⁻¹ • v (𝒢.piece (𝒢.τ k)) ↔
      sphereMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' 𝒢.U j = 𝒢.U k := by
  constructor <;> intro h
  · have h' := hM.image_eq j k g⁻¹ hk (by rw [← h, map_inv, inv_smul_smul])
    rw [← h', ← image_sphereMap_mul, Subgroup.coe_inv, mul_inv_cancel,
      show sphereMap 1 = id from funext sphereMap_one, image_id]
  · have h' := hc.smul_eq j k g⁻¹ hk (by
      rw [← h, ← image_sphereMap_mul, Subgroup.coe_inv, inv_mul_cancel,
        show sphereMap 1 = id from funext sphereMap_one, image_id])
    rw [← h', map_inv, smul_inv_smul]

/-- The gluing isometry intertwines the stabilisers of an edge. -/
theorem loc_mul_s (hc : IsComplete 𝒢 T ι t v) (hv : 𝒢.IsValid) {j : J} {w : W}
    (hw : w • v (𝒢.piece j) = v (𝒢.piece j))
    (hn : w • (t j)⁻¹ • v (𝒢.piece (𝒢.τ j)) = (t j)⁻¹ • v (𝒢.piece (𝒢.τ j))) :
    loc sol ι (𝒢.piece j) w * sol.s (𝒢.τ j) =
      sol.s (𝒢.τ j) * loc sol ι (𝒢.piece (𝒢.τ j)) (t j * w * (t j)⁻¹) := by
  obtain ⟨h, rfl⟩ := hc.exists_eq _ w hw
  have hs : (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ 𝒢.stab j :=
    ⟨h.2, (hM.smul_edge_iff hc j j h rfl).1 hn⟩
  obtain ⟨h', hh', hcar⟩ := hv.exists_carries j _ hs
  rw [hM.t_conj j h ⟨h', hh'.1⟩ hs hh' hcar, hM.loc_apply, hM.loc_apply, sol.s_τ,
    ← sol.s_conj j h ⟨h', hh'.1⟩ hs hh' hcar]
  group

/-- **The representation given by a solution.**  It is conjugate to the deformed groups on the
vertex stabilisers and to the gluing isometries across the edges, it is faithful and discrete,
it preserves the orientation if the vertex groups do, and the images of the discs are a pairing
along the tree. -/
theorem exists_representation (hC : IsComplete 𝒢 T ι t v) (sol : 𝒢.Solution) (hv : 𝒢.IsValid)
    (hat : 𝒢.IsAtoroidal) :
    letI := sphereAction
    ∃ (φ : W →* (UpperHalfSpace ≃ᵢ UpperHalfSpace))
      (cj : I → UpperHalfSpace ≃ᵢ UpperHalfSpace) (D : V → V → Set (OnePoint ℂ)),
      Injective φ ∧ DiscreteTopology (φ.range.comap moebius) ∧
      (∀ i g, φ (ι i g) = cj i * sol.ρ i g * (cj i)⁻¹) ∧
      (∀ j, φ (t j)⁻¹ =
        cj (𝒢.piece j) * sol.s (𝒢.τ j) * (cj (𝒢.piece (𝒢.τ j)))⁻¹) ∧
      ((∀ i (g : 𝒢.G i), (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ orientationPreserving) →
        φ.range ≤ orientationPreserving ∧ ∀ i, cj i ∈ orientationPreserving) ∧
      KleinMaskitCombination.IsTreePairing T φ D ∧
      ∀ j, D (v (𝒢.piece j)) ((t j)⁻¹ • v (𝒢.piece (𝒢.τ j))) =
        sphereMap (cj (𝒢.piece j)) '' (sol.ψ (𝒢.piece j) '' 𝒢.U j) := by
  classical
  let := sphereAction
  let mv : J → W := fun j => (t j)⁻¹
  let nbr : J → V := fun j => mv j • v (𝒢.piece (𝒢.τ j))
  have hmv : ∀ j, mv j • v (𝒢.piece (𝒢.τ j)) = nbr j := fun j => rfl
  have hmτ : ∀ j, mv (𝒢.τ j) = (mv j)⁻¹ := fun j => congrArg (·⁻¹) (hM.t_τ j)
  have hmn : ∀ j, mv j • nbr (𝒢.τ j) = v (𝒢.piece j) := fun j => by
    simp only [nbr, hmτ, hv.τ_τ, smul_inv_smul]
  -- representatives
  choose idx g₀ hg₀ using hC.exists_vert
  let g : V → W := fun x => if x = v (idx x) then 1 else g₀ x
  have hg : ∀ x, g x • v (idx x) = x := fun x => by
    simp only [g]
    split
    · rw [one_smul]; exact Eq.symm ‹_›
    · exact hg₀ x
  have hidx : ∀ i, idx (v i) = i := fun i => hC.eq_of_smul_eq _ _ _ (hg₀ (v i))
  have hg1 : ∀ i, g (v i) = 1 := fun i => by simp [g, hidx]
  have hidx' : ∀ (w : W) {x i}, w • v i = x → idx x = i := fun w x i h =>
    hC.eq_of_smul_eq _ _ (w⁻¹ * g x) (by rw [mul_smul, hg, ← h, inv_smul_smul])
  have hgi : ∀ (h : W) {i x}, h • v i = x →
      ((g x)⁻¹ * h) • v i = v i := fun h i x hx => by
    have := hg x
    rw [hidx' h hx] at this
    rw [mul_smul, hx, inv_smul_eq_iff, this]
  have hw : ∀ (w : W) x, idx (w • x) = idx x := fun w x =>
    hidx' (w * g x) (by rw [mul_smul, hg])
  -- cocycle and transition
  let c : W → V → UpperHalfSpace ≃ᵢ UpperHalfSpace :=
    fun w x => loc sol ι (idx x) ((g (w • x))⁻¹ * w * g x)
  have hcfix : ∀ (w : W) x,
      ((g (w • x))⁻¹ * w * g x) • v (idx x) = v (idx x) := fun w x => by
    rw [mul_assoc]
    exact hgi _ (by rw [mul_smul, hg])
  have hc : ∀ w w' x, c (w * w') x = c w (w' • x) * c w' x := fun w w' x => by
    simp only [c, hw]
    rw [← hM.loc_mul hC (by simpa only [hw] using hcfix w (w' • x)) (hcfix w' x), mul_smul]
    congr 1
    group
  choose ej eh heh using hC.exists_edge
  let ε : V → V → UpperHalfSpace ≃ᵢ UpperHalfSpace := fun x y =>
    if h : T.Adj x y then
      loc sol ι (𝒢.piece (ej x y h)) ((g x)⁻¹ * eh x y h) * sol.s (𝒢.τ (ej x y h)) *
        (loc sol ι (𝒢.piece (𝒢.τ (ej x y h))) ((g y)⁻¹ * (eh x y h * mv (ej x y h))))⁻¹
    else 1
  -- two descriptions of one edge
  have huniq : ∀ {x y} {j k : J} {h h' : W}, h • v (𝒢.piece j) = x → h • nbr j = y →
      h' • v (𝒢.piece k) = x → h' • nbr k = y →
      j = k ∧ (h'⁻¹ * h) • v (𝒢.piece j) = v (𝒢.piece j) ∧
        (h'⁻¹ * h) • nbr j = nbr j := by
    intro x y j k h h' hx hy hx' hy'
    have hpk : 𝒢.piece k = 𝒢.piece j := by rw [← hidx' _ hx, ← hidx' _ hx']
    have hv' : (h'⁻¹ * h) • v (𝒢.piece j) = v (𝒢.piece j) := by
      rw [mul_smul, hx, inv_smul_eq_iff, ← hpk, hx']
    have hn : (h'⁻¹ * h) • nbr j = nbr k := by rw [mul_smul, hy, inv_smul_eq_iff, hy']
    obtain ⟨e, he⟩ := hC.exists_eq _ _ hv'
    have hU := (hM.smul_edge_iff hC j k e hpk).1 (by rw [he]; exact hn)
    obtain ⟨rfl, -⟩ := hv.precise j k hpk.symm _ e.2
      (by rw [hU, inter_self]; exact (hv.isJordanDisc k).interior_closure.2)
    exact ⟨rfl, hv', hn⟩
  have hεeq : ∀ {x y} {j : J} {h : W}, h • v (𝒢.piece j) = x → h • nbr j = y →
      ε x y = loc sol ι (𝒢.piece j) ((g x)⁻¹ * h) * sol.s (𝒢.τ j) *
        (loc sol ι (𝒢.piece (𝒢.τ j)) ((g y)⁻¹ * (h * mv j)))⁻¹ := by
    intro x y j h hx hy
    have hxy : T.Adj x y := hx ▸ hy ▸ hM.adj_smul h (hM.adj j)
    simp only [ε, dif_pos hxy]
    obtain ⟨hex, hey⟩ := heh x y hxy
    generalize eh x y hxy = h₀, ej x y hxy = j₀ at hex hey ⊢
    obtain ⟨rfl, hv', hn⟩ := huniq hx hy hex hey
    have hτ : ((h₀ * mv j) • v (𝒢.piece (𝒢.τ j))) = y := by rw [mul_smul, hmv, hey]
    have hv'' : (t j * (h₀⁻¹ * h) * (t j)⁻¹) • v (𝒢.piece (𝒢.τ j)) =
        v (𝒢.piece (𝒢.τ j)) := by
      rw [mul_smul, mul_smul, hn, smul_inv_smul]
    rw [show (g x)⁻¹ * h = (g x)⁻¹ * h₀ * (h₀⁻¹ * h) by group,
      hM.loc_mul hC (hgi _ hex) hv',
      show (g y)⁻¹ * (h * mv j) = (g y)⁻¹ * (h₀ * mv j) *
        (t j * (h₀⁻¹ * h) * (t j)⁻¹) by simp only [mv]; group,
      hM.loc_mul hC (hgi _ hτ) hv'', mul_assoc (loc sol ι _ _) (loc sol ι _ _),
      hM.loc_mul_s hC hv hv' hn]
    group
  have hrev : ∀ {x y} {j : J} {h : W}, h • v (𝒢.piece j) = x → h • nbr j = y →
      (h * mv j) • v (𝒢.piece (𝒢.τ j)) = y ∧
        (h * mv j) • nbr (𝒢.τ j) = x := fun {x y j h} hx hy =>
    ⟨by rw [mul_smul, hmv, hy], by rw [mul_smul, hmn, hx]⟩
  have hε : ∀ {x y}, T.Adj x y → ε y x = (ε x y)⁻¹ := by
    intro x y hxy
    obtain ⟨j, h, hx, hy⟩ := hC.exists_edge x y hxy
    obtain ⟨hy', hx'⟩ := hrev hx hy
    rw [hεeq hx hy, hεeq hy' hx', hv.τ_τ, hmτ, mul_inv_cancel_right, sol.s_τ]
    group
  have hcL : ∀ (w : W) {x i} {h : W}, h • v i = x →
      c w x * loc sol ι i ((g x)⁻¹ * h) = loc sol ι i ((g (w • x))⁻¹ * (w * h)) := by
    intro w x i h hx
    have := hidx' h hx
    subst this
    simp only [c]
    rw [← hM.loc_mul hC (hcfix w x) (hgi h hx)]
    congr 1
    group
  have hcε : ∀ w {x y}, T.Adj x y → c w x * ε x y = ε (w • x) (w • y) * c w y := by
    intro w x y hxy
    obtain ⟨j, h, hx, hy⟩ := hC.exists_edge x y hxy
    obtain ⟨hy', -⟩ := hrev hx hy
    rw [hεeq hx hy, hεeq (h := w * h) (by rw [mul_smul, hx]) (by rw [mul_smul, hy]),
      mul_assoc w h, ← hcL w hx, ← hcL w hy']
    group
  obtain ⟨x₁⟩ := hM.isTree.connected.nonempty
  set i₀ := idx x₁
  obtain ⟨φ, Φ, hΦ₀, hΦ, hφ⟩ :=
    hM.isTree.exists_hom_of_cocycle hM.adj_smul c hc ε hε hcε (v i₀)
  have hfix : ∀ {i} {w : W}, w • v i = v i →
      φ w = Φ (v i) * loc sol ι i w * (Φ (v i))⁻¹ := by
    intro i w hwi
    have := hφ w (v i)
    simp only [c, hwi, hidx, hg1, inv_one, one_mul, mul_one] at this
    rw [← this, mul_inv_cancel_right]
  have hmove : ∀ j, φ (mv j) = Φ (v (𝒢.piece j)) * sol.s (𝒢.τ j) *
      (Φ (v (𝒢.piece (𝒢.τ j))))⁻¹ := by
    intro j
    have := hφ (mv j) (v (𝒢.piece (𝒢.τ j)))
    simp only [c, hmv, hidx, hg1, mul_one] at this
    rw [hΦ (hM.adj j), hεeq (h := 1) (one_smul _ _) (one_smul _ _), hg1, inv_one, one_mul,
      hM.loc_one, one_mul, one_mul] at this
    rw [eq_mul_inv_iff_mul_eq, this]
    group
  -- the discs
  let D : V → V → Set (OnePoint ℂ) := fun x y =>
    if h : T.Adj x y then
      sphereMap (Φ x * loc sol ι (𝒢.piece (ej x y h)) ((g x)⁻¹ * eh x y h)) ''
        (sol.ψ (𝒢.piece (ej x y h)) '' 𝒢.U (ej x y h))
    else ∅
  have hDeq : ∀ {x y} {j : J} {h : W}, h • v (𝒢.piece j) = x → h • nbr j = y →
      D x y = sphereMap (Φ x * loc sol ι (𝒢.piece j) ((g x)⁻¹ * h)) ''
        (sol.ψ (𝒢.piece j) '' 𝒢.U j) := by
    intro x y j h hx hy
    have hxy : T.Adj x y := hx ▸ hy ▸ hM.adj_smul h (hM.adj j)
    simp only [D, dif_pos hxy]
    obtain ⟨hex, hey⟩ := heh x y hxy
    generalize eh x y hxy = h₀, ej x y hxy = j₀ at hex hey ⊢
    obtain ⟨rfl, hv', hn⟩ := huniq hx hy hex hey
    obtain ⟨e, he⟩ := hC.exists_eq _ _ hv'
    rw [show (g x)⁻¹ * h = (g x)⁻¹ * h₀ * (h₀⁻¹ * h) by group, hM.loc_mul hC (hgi _ hex) hv',
      ← mul_assoc, ← he, hM.loc_apply, image_sphereMap_mul (Φ x * _) (sol.ρ _ _), sol.image_conj,
      (hM.smul_edge_iff hC j j e rfl).1 (by rw [he]; exact hn)]
  have hDimage : ∀ w {x y}, T.Adj x y → D (w • x) (w • y) = sphereMap (φ w) '' D x y := by
    intro w x y hxy
    obtain ⟨j, h, hx, hy⟩ := hC.exists_edge x y hxy
    rw [hDeq hx hy, hDeq (h := w * h) (by rw [mul_smul, hx]) (by rw [mul_smul, hy]),
      ← image_sphereMap_mul, ← mul_assoc (φ w), hφ, mul_assoc (Φ (w • x)) (c w x), hcL w hx]
  have hreg : ∀ {x y}, T.Adj x y → interior (closure (D x y)) = D x y ∧ (D x y).Nonempty := by
    intro x y hxy
    obtain ⟨j, h, hx, hy⟩ := hC.exists_edge x y hxy
    obtain ⟨hU, hne⟩ := (hv.isJordanDisc j).interior_closure
    rw [hDeq hx hy]
    refine ⟨?_, (hne.image _).image _⟩
    rw [← coe_sphereHomeomorph, ← Homeomorph.image_closure, ← Homeomorph.image_closure,
      ← Homeomorph.image_interior, ← Homeomorph.image_interior, hU]
  have hcompl : ∀ {x y}, T.Adj x y → D y x = (closure (D x y))ᶜ := by
    intro x y hxy
    obtain ⟨j, h, hx, hy⟩ := hC.exists_edge x y hxy
    obtain ⟨hy', hx'⟩ := hrev hx hy
    rw [hDeq hx hy, hDeq hy' hx', hΦ hxy, hεeq hx hy]
    rw [show Φ x * (loc sol ι (𝒢.piece j) ((g x)⁻¹ * h) * sol.s (𝒢.τ j) *
        (loc sol ι (𝒢.piece (𝒢.τ j)) ((g y)⁻¹ * (h * mv j)))⁻¹) *
          loc sol ι (𝒢.piece (𝒢.τ j)) ((g y)⁻¹ * (h * mv j)) =
        Φ x * loc sol ι (𝒢.piece j) ((g x)⁻¹ * h) * sol.s (𝒢.τ j) by group,
      image_sphereMap_mul, sol.s_image (𝒢.τ j), hv.τ_τ, ← coe_sphereHomeomorph,
      Homeomorph.image_compl, Homeomorph.image_closure]
  -- two edges leaving one vertex
  have hpair : ∀ {x y z}, T.Adj y x → T.Adj y z → x ≠ z →
      Disjoint (D y x) (D y z) ∧ D y z ≠ (closure (D y x))ᶜ := by
    intro x y z hyx hyz hxz
    obtain ⟨k, h', hy', hx⟩ := hC.exists_edge y x hyx
    obtain ⟨j, h, hy, hz⟩ := hC.exists_edge y z hyz
    have hpk : 𝒢.piece k = 𝒢.piece j := by rw [← hidx' _ hy, ← hidx' _ hy']
    have hv' : (h'⁻¹ * h) • v (𝒢.piece j) = v (𝒢.piece j) := by
      rw [mul_smul, hy, inv_smul_eq_iff, ← hpk, hy']
    obtain ⟨e, he'⟩ := hC.exists_eq _ _ hv'
    set γ : UpperHalfSpace ≃ᵢ UpperHalfSpace := ↑e with hγ
    have hne : sphereMap γ '' 𝒢.U j ≠ 𝒢.U k := fun he => by
      have : (h'⁻¹ * h) • nbr j = nbr k := he' ▸ (hM.smul_edge_iff hC j k e hpk).2 he
      rw [mul_smul, hz, inv_smul_eq_iff, hx] at this
      exact hxz this.symm
    set F := sphereHomeomorph (Φ y * loc sol ι (𝒢.piece j) ((g y)⁻¹ * h'))
    have hDz : D y z = F '' (sol.ψ (𝒢.piece j) '' (sphereMap γ '' 𝒢.U j)) := by
      rw [hDeq hy hz, show (g y)⁻¹ * h = (g y)⁻¹ * h' * (h'⁻¹ * h) by group,
        hM.loc_mul hC (hgi _ (hpk ▸ hy')) hv', ← mul_assoc, image_sphereMap_mul,
        ← he', hM.loc_apply, sol.image_conj]
      rfl
    have hDx : D y x = F '' (sol.ψ (𝒢.piece j) '' 𝒢.U k) := by
      rw [hDeq hy' hx, hpk]
      rfl
    constructor
    · rw [hDz, hDx, disjoint_image_iff F.injective, disjoint_image_iff (sol.ψ _).injective,
        disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
      intro hn
      obtain ⟨rfl, hs⟩ := hv.precise j k hpk.symm γ e.2 (by rwa [inter_comm])
      exact hne hs.2
    · intro he
      rw [hDz, hDx, ← Homeomorph.image_closure, ← Homeomorph.image_closure,
        ← Homeomorph.image_compl, ← Homeomorph.image_compl,
        (F.injective.image_injective).eq_iff, (sol.ψ _).injective.image_injective.eq_iff] at he
      have hle : 𝒢.stab k ≤ setStabiliser (sphereMap γ '' 𝒢.U j) := fun a ha => by
        rw [mem_setStabiliser, he, ← coe_sphereHomeomorph, Homeomorph.image_compl,
          Homeomorph.image_closure, coe_sphereHomeomorph, mem_setStabiliser.1 ha.2]
      have := hat.relIndex_eq_zero k j hpk.symm γ (hpk.symm ▸ e.2) hne
      rw [Subgroup.relIndex_eq_one.2 hle] at this
      exact one_ne_zero this
  have hP : KleinMaskitCombination.IsTreePairing T φ D := by
    refine .of_disjoint hM.isTree hM.adj_smul (fun w {x y} hxy a => ?_) (fun h => (hreg h).1)
      (fun h => (hreg h).2) (fun h => ?_) (fun h => ?_) (fun h h' hne => (hpair h h' hne).1)
      (fun h h' hne => by rw [hcompl h.symm]; exact (hpair h.symm h' hne).2)
    · rw [hDimage w hxy]
      exact (sphereHomeomorph (φ w)).injective.mem_set_image
    · rw [hcompl h]
      exact disjoint_left.2 fun a ha hn => hn (subset_closure ha)
    · rw [hcompl h, dense_iff_closure_eq, closure_union, eq_univ_iff_forall]
      exact fun a => or_iff_not_imp_left.2 fun ha => subset_closure ha
  refine ⟨φ, fun i => Φ (v i), D, ?_, ?_, fun i e => by
      rw [hfix (hM.smul_vertex i e), hM.loc_apply],
    hmove, ?_, hP, fun j => by
      rw [hDeq (h := 1) (one_smul _ _) (one_smul _ _), hg1, inv_one, one_mul, hM.loc_one, mul_one]⟩
  · -- faithfulness
    have hker : ∀ (x : V) (w : W), w • x = x → φ w = 1 → w = 1 := fun x w hwx h1 => by
      have := hφ w x
      rw [h1, one_mul, hwx, left_eq_mul] at this
      have h2 := hM.loc_injective hC hv (hcfix w x) this
      rw [hwx] at h2
      rw [show w = g x * ((g x)⁻¹ * w * g x) * (g x)⁻¹ by group, h2, mul_one, mul_inv_cancel]
    by_cases hedge : ∃ y, T.Adj (v i₀) y
    · obtain ⟨y, hy⟩ := hedge
      exact hP.injective hy fun w h _ h1 => hker _ w h h1
    · exact (injective_iff_map_eq_one φ).2 fun w h1 => hker (v i₀) w (by
        obtain ⟨p⟩ := hM.isTree.connected.preconnected (v i₀) (w • v i₀)
        generalize hz : w • v i₀ = z at p
        cases p with
        | nil => rfl
        | cons h _ => exact absurd ⟨_, h⟩ hedge) h1
  · -- discreteness
    have := sol.discrete i₀
    have hsub : ∀ {w : W}, w • v i₀ = v i₀ → φ w ∈ (sol.ρ i₀).range := fun {w} h => by
      obtain ⟨e, he⟩ := hC.exists_eq _ _ h
      rw [hfix h, hΦ₀, one_mul, inv_one, mul_one, ← he, hM.loc_apply]
      exact ⟨_, rfl⟩
    by_cases hedge : ∃ y, T.Adj (v i₀) y
    · obtain ⟨y, hy⟩ := hedge
      let E : Subgroup (W × SL(2, ℂ)) :=
        (φ.comp (MonoidHom.fst W SL(2, ℂ))).eqLocus (moebius.comp (MonoidHom.snd W SL(2, ℂ)))
      let := MulAction.compHom V ((MonoidHom.fst W SL(2, ℂ)).comp E.subtype)
      let := MulAction.compHom (OnePoint ℂ)
        (Matrix.SpecialLinearGroup.toGL : SL(2, ℂ) →* GL (Fin 2) ℂ)
      have hP' : KleinMaskitCombination.IsTreePairing T
          ((MonoidHom.snd W SL(2, ℂ)).comp E.subtype) D :=
        { isTree := hP.isTree
          adj_smul := fun w {_ _} h => hP.adj_smul w.1.1 h
          smul_mem_iff := fun w {x y} h a => by
            have hw : φ w.1.1 = moebius w.1.2 := w.2
            have := hP.smul_mem_iff w.1.1 h a
            change moebiusAtInfinity w.1.2 a ∈ D (w.1.1 • x) (w.1.1 • y) ↔ a ∈ D x y
            rwa [← sphereMap_moebius, ← hw]
          isOpen := hP.isOpen
          nonempty := hP.nonempty
          disjoint := hP.disjoint
          subset := hP.subset
          not_subset_closure := hP.not_subset_closure }
      have : DiscreteTopology ((MulAction.stabilizer E (v i₀)).map
          ((MonoidHom.snd W SL(2, ℂ)).comp E.subtype)) := by
        refine DiscreteTopology.of_subset (s := (((sol.ρ i₀).range.comap moebius :
          Subgroup SL(2, ℂ)) : Set SL(2, ℂ))) inferInstance ?_
        rintro _ ⟨w, hw, rfl⟩
        have h : φ w.1.1 = moebius w.1.2 := w.2
        show moebius w.1.2 ∈ (sol.ρ i₀).range
        exact h ▸ hsub hw
      have hd := hP'.discreteTopology_range OnePoint.continuous_sl_smul_left hy
      refine DiscreteTopology.of_subset hd fun B hB => ?_
      obtain ⟨w, hw⟩ := hB
      exact ⟨⟨(w, B), hw⟩, rfl⟩
    · refine DiscreteTopology.of_subset (s := (((sol.ρ i₀).range.comap moebius :
        Subgroup SL(2, ℂ)) : Set SL(2, ℂ))) inferInstance fun B hB => ?_
      obtain ⟨w, hw⟩ := hB
      show moebius B ∈ (sol.ρ i₀).range
      refine hw ▸ hsub ?_
      obtain ⟨p⟩ := hM.isTree.connected.preconnected (v i₀) (w • v i₀)
      generalize hz : w • v i₀ = z at p
      cases p with
      | nil => rfl
      | cons h _ => exact absurd ⟨_, h⟩ hedge
  · -- orientation
    intro hor
    have hloc : ∀ i w, loc sol ι i w ∈ orientationPreserving := fun i w => by
      simp only [loc]
      split
      · exact (sol.orientation i _).2 (hor i _)
      · exact one_mem _
    have hΦN : ∀ x, Φ x ∈ orientationPreserving := fun x => by
      obtain ⟨p⟩ := hM.isTree.connected.preconnected (v i₀) x
      suffices ∀ {a b : V} (p : T.Walk a b), Φ a ∈ orientationPreserving →
          Φ b ∈ orientationPreserving from this p (hΦ₀ ▸ one_mem _)
      intro a b p ha
      induction p with
      | nil => exact ha
      | @cons a' b' _ h p ih =>
        obtain ⟨j, w, ha', hb'⟩ := hC.exists_edge a' b' h
        refine ih ?_
        rw [hΦ h, hεeq ha' hb']
        exact mul_mem ha (mul_mem (mul_mem (hloc _ _) (sol.s_orientation _))
          (inv_mem (hloc _ _)))
    refine ⟨?_, fun i => hΦN _⟩
    rintro _ ⟨w, rfl⟩
    rw [eq_mul_inv_of_mul_eq (hφ w (v i₀))]
    exact mul_mem (mul_mem (hΦN _) (hloc _ _)) (inv_mem (hΦN _))

end IsTreeModel

end GluingData

end Kleinian.Gluing
