/-
The parts of a fixed map at the vertices of its graph, as polar maps.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.AssemblyNodes
import Canon.Lemmas.GromovWitten.VirtualClass.ChartMap
import Canon.Lemmas.Manifold.LocalDiffeomorphCancel

/-!
# The parts of a fixed map at the vertices

A stable map that a torus fixes has a polar map at every vertex of its graph: it is zero on the
curve of the vertex, and a power on a sphere for every cover that ends there.  The fixed map is
glued from these polar maps.

## Main definitions

* `GromovWitten.FixedMaps.IsVertexPart`: the part at a vertex.

## Main results

* `GromovWitten.FixedMaps.IsVertexPart.isRoots`: the covers are roots.
* `GromovWitten.FixedMaps.IsAssembly.exists_isGraphGlued`: the parts are glued to the fixed map.
-/

open Function Set Topology OnePoint StableMappingClass.Moduli StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane Manifold
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

/-- The images of the nodes of a disjoint union. -/
theorem PolarMap.image_nodePairs_sumCurve {a N : ℕ} {n : Fin a → ℕ} {μ : ∀ v, Fin (n v) → ℕ}
    (P : ∀ v, PolarMap (μ v)) (σ : (Σ v, Fin (n v)) ≃ Fin N) {X : Type*}
    (F : (sumCurve P σ).carrier → X) : Sym2.map F '' (sumCurve P σ).nodePairs =
      ⋃ v, Sym2.map (fun x => F (inSum P σ v x)) '' (P v).curve.nodePairs := by
  rw [nodePairs_sumCurve, image_iUnion]
  simp only [image_image, Sym2.map_map]
  rfl

namespace FixedMaps

variable {g d a b e : ℕ} {Γ : FixedGraph g d 0 a b e}

/-- The polar map `P` with the root vectors `t` is the **part of a fixed map** at the vertex `v`: it
is zero on the curve `C` of the vertex, if there is one, and a power on the sphere `s k` for every
cover that ends at the vertex. -/
structure IsVertexPart (v : Fin a ⊕ Fin b) (C : StableNodalCurve (Γ.genus v) (numPoints Γ ![] v))
    (P : PolarMap fun k : Fin (slots Γ ![] v).length => placeDegree Γ v k)
    (t : Fin (slots Γ ![] v).length → ℂ) (i : C.carrier → P.curve.carrier)
    (s : Fin (slots Γ ![] v).length → OnePoint ℂ → P.curve.carrier) : Prop where
  curve : ¬ IsPoint Γ ![] v → MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i ∧ IsOpenEmbedding i ∧
    ∀ x, P.toFun (i x) = ((0 : ℂ) : OnePoint ℂ)
  sphere : ∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (s k) ∧ IsOpenEmbedding (s k) ∧
    ∀ z, P.toFun (s k z) = OnePoint.map (· ^ placeDegree Γ v k) z
  bijective : Bijective (Sum.elim (fun p : {_x : C.carrier // ¬ IsPoint Γ ![] v} => i p.1)
    fun p : Fin (slots Γ ![] v).length × OnePoint ℂ => s p.1 p.2)
  mem_nodePairs : ∀ z, z ∈ P.curve.nodePairs ↔
    (¬ IsPoint Γ ![] v ∧ z ∈ Sym2.map i '' C.nodePairs) ∨
    (∃ (x : Fin (numPoints Γ ![] v)) (k : Fin (slots Γ ![] v).length), ¬ IsPoint Γ ![] v ∧
      (x : ℕ) = k ∧ z = s(i (C.mark x), s k ((0 : ℂ) : OnePoint ℂ))) ∨
    ∃ k l, k ≠ l ∧ IsPoint Γ ![] v ∧ z = s(s k ((0 : ℂ) : OnePoint ℂ), s l ((0 : ℂ) : OnePoint ℂ))
  mark : ∀ k, P.curve.mark k = s k ∞
  vector : ∀ k, t k = curveDeriv (fun w : ℂ => s k (sphereInv (w : OnePoint ℂ))) (0 : ℂ) 1

/-- The coordinate `1 / z` and powers. -/
theorem map_pow_sphereInv {m : ℕ} (hm : m ≠ 0) (z : OnePoint ℂ) :
    OnePoint.map (· ^ m) (sphereInv z) = sphereInv (OnePoint.map (· ^ m) z) := by
  induction z using OnePoint.rec with
  | infty => simp [hm]
  | coe z =>
    rcases eq_or_ne z 0 with rfl | hz
    · simp [hm]
    · simp [sphereInv_coe_of_ne hz, sphereInv_coe_of_ne (pow_ne_zero m hz)]

section Gluing

variable {C : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ ![] v)} {f : StableMap g 0 d}
  {i : ∀ v, (C v).carrier → f.curve.carrier} {j : Fin e → OnePoint ℂ → f.curve.carrier}

/-- The part at a vertex is mapped to the fixed map. -/
theorem IsVertexPart.exists_map {v : Fin a ⊕ Fin b}
    {P : PolarMap fun k : Fin (slots Γ ![] v).length => placeDegree Γ v k}
    {t : Fin (slots Γ ![] v).length → ℂ} {i' : (C v).carrier → P.curve.carrier}
    {s : Fin (slots Γ ![] v).length → OnePoint ℂ → P.curve.carrier}
    (h : IsVertexPart v (C v) P t i' s) (hA : IsAssembly (n := 0) Γ ![] C f i j) :
    ∃ J : P.curve.carrier → f.curve.carrier, (¬ IsPoint Γ ![] v → ∀ x, J (i' x) = i v x) ∧
      (∀ k z, J (s k z) = j (slotEdge Γ v k) (cond v.isRight (sphereInv z) z)) ∧
      (∀ y, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω J y) ∧
        ∀ y, f.toFun (J y) = cond v.isRight (sphereInv (P.toFun y)) (P.toFun y) := by
  let B := Equiv.ofBijective _ h.bijective
  let J (y) := Sum.elim (fun p : {_x : (C v).carrier // ¬ IsPoint Γ ![] v} => i v p.1)
    (fun p : Fin (slots Γ ![] v).length × OnePoint ℂ =>
      j (slotEdge Γ v p.1) (cond v.isRight (sphereInv p.2) p.2)) (B.symm y)
  have h1 (hv : ¬ IsPoint Γ ![] v) (x) : J (i' x) = i v x := by
    have : B.symm (i' x) = .inl ⟨x, hv⟩ := B.symm_apply_eq.2 rfl
    simp only [J, this, Sum.elim_inl]
  have h2 (k z) : J (s k z) = j (slotEdge Γ v k) (cond v.isRight (sphereInv z) z) := by
    have : B.symm (s k z) = .inr (k, z) := B.symm_apply_eq.2 rfl
    simp only [J, this, Sum.elim_inr]
  refine ⟨J, h1, h2, fun y => ?_, fun y => ?_⟩
  · obtain ⟨⟨x, hv⟩ | ⟨k, z⟩, rfl⟩ := h.bijective.2 y
    · change IsLocalDiffeomorphAt _ _ _ J (i' x)
      refine IsLocalDiffeomorphAt.of_comp_right (isLocalDiffeomorphAt_of_injOn isOpen_univ
        (h.curve hv).1.mdifferentiableOn (h.curve hv).2.1.injective.injOn (mem_univ x)) ?_
      rw [show J ∘ i' = i v from funext (h1 hv)]
      exact isLocalDiffeomorphAt_of_injOn isOpen_univ (hA.curve v hv).1.mdifferentiableOn
        (hA.curve v hv).2.1.injective.injOn (mem_univ x)
    · have hσ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : OnePoint ℂ => cond v.isRight (sphereInv z) z) ∧
          Injective fun z : OnePoint ℂ => cond v.isRight (sphereInv z) z := by
        rcases v with v | v
        exacts [⟨mdifferentiable_id, injective_id⟩,
          ⟨mdifferentiable_sphereInv, sphereInvHomeomorph.injective⟩]
      change IsLocalDiffeomorphAt _ _ _ J (s k z)
      refine IsLocalDiffeomorphAt.of_comp_right (isLocalDiffeomorphAt_of_injOn isOpen_univ
        (h.sphere k).1.mdifferentiableOn (h.sphere k).2.1.injective.injOn (mem_univ z)) ?_
      rw [show J ∘ s k = j (slotEdge Γ v k) ∘ fun z => cond v.isRight (sphereInv z) z from
        funext (h2 k)]
      exact isLocalDiffeomorphAt_of_injOn isOpen_univ ((hA.cover _).1.comp hσ.1).mdifferentiableOn
        ((hA.cover _).2.1.injective.comp hσ.2).injOn (mem_univ z)
  · obtain ⟨⟨x, hv⟩ | ⟨k, z⟩, rfl⟩ := h.bijective.2 y
    · simp only [Sum.elim_inl]
      rw [h1 hv, (hA.curve v hv).2.2, (h.curve hv).2.2]
      rcases v with v | v <;> simp [endPoint]
    · simp only [Sum.elim_inr]
      rw [h2, (hA.cover _).2.2, (h.sphere k).2.2, degree_slotEdge]
      rcases v with v | v
      · rfl
      · exact map_pow_sphereInv (placeDegree_pos _).ne' z

variable {P : ∀ v, PolarMap fun k : Fin (slots Γ ![] v).length => placeDegree Γ v k}
  {t : ∀ v, Fin (slots Γ ![] v).length → ℂ} {i' : ∀ v, (C v).carrier → (P v).curve.carrier}
  {s : ∀ v, Fin (slots Γ ![] v).length → OnePoint ℂ → (P v).curve.carrier}

/-- The covers are roots of the part at a vertex. -/
theorem IsVertexPart.isRoots {v : Fin a ⊕ Fin b} (h : IsVertexPart v (C v) (P v) (t v) (i' v) (s v))
    (R : ℝ) : (P v).IsRoots R fun k u => s v k (sphereInv (u : OnePoint ℂ)) where
  isLocalDiffeomorphAt k u _ := (isLocalDiffeomorphAt_sphereInv_coe u).comp 𝓘(ℂ) _
    (isLocalDiffeomorphAt_of_injOn isOpen_univ (h.sphere k).1.mdifferentiableOn
      (h.sphere k).2.1.injective.injOn (mem_univ _))
  injOn k := ((h.sphere k).2.1.injective.comp
    (sphereInvHomeomorph.injective.comp OnePoint.coe_injective)).injOn
  disjoint k l hkl := by
    refine disjoint_left.2 ?_
    rintro _ ⟨u, -, rfl⟩ ⟨w, -, hw⟩
    exact hkl (congrArg Prod.fst (Sum.inr_injective
      (h.bijective.1 (a₁ := .inr (l, sphereInv w)) (a₂ := .inr (k, sphereInv u)) hw))).symm
  apply_zero k := by rw [h.mark, sphereInv_zero]
  toFun_apply k u _ := by
    rw [(h.sphere k).2.2, map_pow_sphereInv (placeDegree_pos _).ne', OnePoint.map_some]
  exists_apply_eq x hx := by
    obtain ⟨⟨x, hv⟩ | ⟨k, z⟩, rfl⟩ := h.bijective.2 x
    · simp only [Sum.elim_inl, (h.curve hv).2.2, sphereInv_zero] at hx
      exact absurd hx infty_notMem_sphereDisc
    · simp only [Sum.elim_inr, (h.sphere k).2.2] at hx
      rw [← map_pow_sphereInv (placeDegree_pos _).ne'] at hx
      refine ⟨k, ?_⟩
      rw [Sum.elim_inr, ← sphereInv_sphereInv z]
      generalize sphereInv z = w at hx
      induction w using OnePoint.rec with
      | infty => exact absurd hx infty_notMem_sphereDisc
      | coe w => exact ⟨w, coe_pow_mem_sphereDisc.1 hx, rfl⟩
  toFun_branch p := by
    obtain ⟨z, hz, hp⟩ := (P v).curve.mem_branchSet_iff_exists_pair.1 (mem_range_self p)
    have h0 (k) : (P v).toFun (s v k ((0 : ℂ) : OnePoint ℂ)) = ((0 : ℂ) : OnePoint ℂ) := by
      rw [(h.sphere k).2.2, OnePoint.map_some, zero_pow (placeDegree_pos _).ne']
    have h1 : (P v).toFun ((P v).curve.branch p) = ((0 : ℂ) : OnePoint ℂ) := by
      obtain ⟨hv, w, -, rfl⟩ | ⟨x, k, hv, -, rfl⟩ | ⟨k, l, -, -, rfl⟩ := (h.mem_nodePairs z).1 hz
      · obtain ⟨x, -, hx⟩ := Sym2.mem_map.1 hp
        rw [← hx, (h.curve hv).2.2]
      · obtain hx | hx := Sym2.mem_iff.1 hp
        · rw [hx, (h.curve hv).2.2]
        · rw [hx, h0]
      · obtain hx | hx := Sym2.mem_iff.1 hp <;> rw [hx, h0]
    rw [h1, sphereInv_zero]
    exact infty_notMem_sphereDisc

/-- **The parts at the vertices are glued** to the fixed map. -/
theorem IsAssembly.exists_isGraphGlued (hA : IsAssembly (n := 0) Γ ![] C f i j)
    (h : ∀ v, IsVertexPart v (C v) (P v) (t v) (i' v) (s v)) (R : ℝ) :
    ∃ J, IsGraphGlued Γ f P R (fun v k u => s v k (sphereInv (u : OnePoint ℂ))) J := by
  choose J hJi hJs hJd hJf using fun v => (h v).exists_map hA
  have hinj {v w : Fin a ⊕ Fin b} (hvw : v.isRight = w.isRight) {x y} (hxy : J v x = J w y) :
      (⟨v, x⟩ : Σ v, (P v).curve.carrier) = ⟨w, y⟩ := by
    obtain ⟨⟨x, hv⟩ | ⟨k, z⟩, rfl⟩ := (h v).bijective.2 x <;>
      obtain ⟨⟨y, hw⟩ | ⟨l, w⟩, rfl⟩ := (h w).bijective.2 y <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at hxy ⊢
    · rw [hJi v hv, hJi w hw] at hxy
      cases hA.curve_injective hv hw hxy
      rfl
    · rw [hJi v hv, hJs] at hxy
      exact absurd hxy (hA.curve_ne_cover hv _ _ _)
    · rw [hJi w hw, hJs] at hxy
      exact absurd hxy.symm (hA.curve_ne_cover hw _ _ _)
    · rw [hJs, hJs] at hxy
      obtain ⟨h1, h2⟩ := hA.cover_injective hxy
      cases slotEdge_injective hvw h1
      rcases v with v | v
      · rw [show z = w from h2]
      · rw [sphereInvHomeomorph.injective h2]
  have hsurj (y : f.curve.carrier) {r : Bool} (hy : f.toFun y ≠ endPoint (!r)) :
      ∃ v x, v.isRight = r ∧ J v x = y := by
    obtain ⟨⟨v, x⟩ | ⟨k, z⟩, rfl⟩ := hA.bijective.2 y
    · refine ⟨v, i' v x, ?_, hJi v v.2 x⟩
      simp only [Sum.elim_inl, (hA.curve v v.2).2.2] at hy
      by_contra h
      exact hy (congrArg endPoint (Bool.eq_not_of_ne h))
    · obtain ⟨x, hx⟩ := exists_slotEdge_eq (Γ := Γ) k r
      refine ⟨_, s _ x (cond r (sphereInv z) z), isRight_slotVertex _, ?_⟩
      rw [hJs, hx, isRight_slotVertex]
      cases r
      exacts [rfl, congrArg (j k) (sphereInv_sphereInv z)]
  have hend (v k) :
      J v (s v k ((0 : ℂ) : OnePoint ℂ)) = j (slotEdge Γ v k) (endPoint v.isRight) := by
    rw [hJs]
    rcases v with v | v
    exacts [rfl, congrArg (j _) sphereInv_zero]
  have hnode (z : Sym2 f.curve.carrier) :
      z ∈ f.curve.nodePairs ↔ ∃ v, z ∈ Sym2.map (J v) '' (P v).curve.nodePairs := by
    rw [hA.mem_nodePairs]
    constructor
    · rintro (⟨v, hv, w, hw, rfl⟩ | ⟨v, x, q, hv, hq, rfl⟩ | ⟨q, r, hqr, hv, hp, rfl⟩)
      · refine ⟨v, _, ((h v).mem_nodePairs _).2 (.inl ⟨hv, w, hw, rfl⟩), ?_⟩
        rw [Sym2.map_map, show J v ∘ i' v = i v from funext (hJi v hv)]
      · obtain ⟨hx, hq⟩ := List.getElem?_eq_some_iff.1 hq
        have h1 := getElem_slots v ⟨x, hx⟩
        rw [Fin.getElem_fin, hq] at h1
        obtain rfl := Sum.inl_injective h1
        refine ⟨v, _, ((h v).mem_nodePairs _).2 (.inr (.inl ⟨x, ⟨x, hx⟩, hv, rfl, rfl⟩)), ?_⟩
        rw [Sym2.map_mk, hJi v hv, hend]
      · obtain ⟨k, hk⟩ := exists_slotEdge_eq (Γ := Γ) q.1 q.2
        obtain ⟨l, hl⟩ : ∃ l, slotEdge Γ (slotVertex Γ ![] (.inl q)) l = r.1 :=
          hv ▸ exists_slotEdge_eq r.1 r.2
        have hs : q.2 = r.2 := by
          rw [← isRight_slotVertex (Γ := Γ) (m := ![]), hv, isRight_slotVertex]
        refine ⟨_, _, ((h _).mem_nodePairs _).2 (.inr (.inr ⟨k, l, ?_, hp, rfl⟩)), ?_⟩
        · rintro rfl
          exact hqr (Prod.ext (hk.symm.trans hl) hs)
        · rw [Sym2.map_mk, hend, hend, hk, hl, isRight_slotVertex, ← hs]
    · rintro ⟨v, w, hw, rfl⟩
      obtain ⟨hv, w, hw', rfl⟩ | ⟨x, k, hv, hx, rfl⟩ | ⟨k, l, hkl, hv, rfl⟩ :=
        ((h v).mem_nodePairs w).1 hw
      · refine .inl ⟨v, hv, w, hw', ?_⟩
        rw [Sym2.map_map, show J v ∘ i' v = i v from funext (hJi v hv)]
      · refine .inr (.inl ⟨v, x, (slotEdge Γ v k, v.isRight), hv, ?_, ?_⟩)
        · rw [hx, List.getElem?_eq_getElem k.2, ← Fin.getElem_fin, getElem_slots]
        · rw [Sym2.map_mk, hJi v hv, hend]
      · have hs (k) : slotVertex Γ ![] (.inl (slotEdge Γ v k, v.isRight)) = v :=
          mem_slots.1 (getElem_slots v k ▸ List.getElem_mem k.2)
        refine .inr (.inr ⟨(slotEdge Γ v k, v.isRight), (slotEdge Γ v l, v.isRight), fun hkl' => ?_,
          (hs k).trans (hs l).symm, (hs k).symm ▸ hv, ?_⟩)
        · exact hkl (eq_of_heq (Sigma.mk.inj_iff.1
            (slotEdge_injective rfl (congrArg Prod.fst hkl'))).2)
        · rw [Sym2.map_mk, hend, hend]
  have hL (k u) : (fun p : Σ v, (P (.inl v)).curve.carrier => J (.inl p.1) p.2)
      (PolarMap.sumRoots (fun v => P (.inl v)) (leftSlots Γ)
        (fun v k u => s (.inl v) k (sphereInv (u : OnePoint ℂ))) k u) = j k (sphereInv u) := by
    obtain ⟨⟨v, x⟩, rfl⟩ := (leftSlots Γ).surjective k
    rw [PolarMap.sumRoots_apply]
    exact hJs (.inl v) x _
  have hR (k u) : (fun p : Σ v, (P (.inr v)).curve.carrier => J (.inr p.1) p.2)
      (PolarMap.sumRoots (fun v => P (.inr v)) (rightSlots Γ)
        (fun v k u => s (.inr v) k (sphereInv (u : OnePoint ℂ))) k u) = j k u := by
    obtain ⟨⟨v, x⟩, rfl⟩ := (rightSlots Γ).surjective k
    rw [PolarMap.sumRoots_apply]
    exact (hJs (.inr v) x _).trans (congrArg (j _) (sphereInv_sphereInv _))
  have hfL (v x) : f.toFun (J (.inl v) x) = (P (.inl v)).toFun x := hJf (.inl v) x
  have hfR (v x) : sphereInv (f.toFun (J (.inr v) x)) = (P (.inr v)).toFun x :=
    (congrArg sphereInv (hJf (.inr v) x)).trans (sphereInv_sphereInv _)
  refine ⟨J, {
    isLocalDiffeomorphAt_left := fun ⟨v, x⟩ _ => .of_comp_right
      (PolarMap.isLocalDiffeomorphAt_inSum (fun v => P (.inl v)) (leftSlots Γ) v x) (hJd (.inl v) x)
    isLocalDiffeomorphAt_right := fun ⟨v, x⟩ _ => .of_comp_right
      (PolarMap.isLocalDiffeomorphAt_inSum (fun v => P (.inr v)) (rightSlots Γ) v x)
        (hJd (.inr v) x)
    bijOn_left := ⟨fun ⟨v, x⟩ hx => mem_of_eq_of_mem (s := sphereDisc R) (hfL v x) hx,
      fun ⟨v, x⟩ _ ⟨w, y⟩ _ hxy => ?_, fun y hy => ?_⟩
    bijOn_right := ⟨fun ⟨v, x⟩ hx => mem_of_eq_of_mem (s := sphereDisc R) (hfR v x) hx,
      fun ⟨v, x⟩ _ ⟨w, y⟩ _ hxy => ?_, fun y hy => ?_⟩
    apply_left := fun ⟨v, x⟩ _ => hJf (.inl v) x
    apply_right := fun ⟨v, x⟩ _ => hJf (.inr v) x
    apply_root := fun k u _ _ hu => (hL k u).trans
      ((congrArg (j k) (sphereInv_coe_of_ne hu)).trans (hR k u⁻¹).symm)
    nodePairs_eq := ?_ }⟩
  · cases hinj (v := .inl v) (w := .inl w) rfl hxy
    rfl
  · obtain ⟨v | v, x, hv, rfl⟩ := hsurj y (r := false) fun h =>
      infty_notMem_sphereDisc (mem_of_eq_of_mem h.symm hy)
    · exact ⟨⟨v, x⟩, mem_of_eq_of_mem (s := sphereDisc R) (hfL v x).symm hy, rfl⟩
    · cases hv
  · cases hinj (v := .inr v) (w := .inr w) rfl hxy
    rfl
  · obtain ⟨v | v, x, hv, rfl⟩ := hsurj y (r := true) fun h => infty_notMem_sphereDisc
      (mem_of_eq_of_mem (sphereInv_zero.symm.trans (congrArg sphereInv h.symm)) hy)
    · cases hv
    · exact ⟨⟨v, x⟩, mem_of_eq_of_mem (s := sphereDisc R) (hfR v x).symm hy, rfl⟩
  · ext z
    rw [hnode, Sum.exists]
    exact or_congr (mem_iUnion.symm.trans (.of_eq (congrArg (z ∈ ·)
      (PolarMap.image_nodePairs_sumCurve (fun v => P (.inl v)) (leftSlots Γ)
        fun p => J (.inl p.1) p.2).symm))) (mem_iUnion.symm.trans (.of_eq (congrArg (z ∈ ·)
          (PolarMap.image_nodePairs_sumCurve (fun v => P (.inr v)) (rightSlots Γ)
            fun p => J (.inr p.1) p.2).symm)))

end Gluing

end FixedMaps

end GromovWitten
