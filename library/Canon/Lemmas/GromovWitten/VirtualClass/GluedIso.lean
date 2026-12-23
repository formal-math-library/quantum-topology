/-
Two curves glued from polar maps are isomorphic if and only if the polar maps are.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.Glue
import Canon.Lemmas.GromovWitten.VirtualClass.Paste
import Canon.Lemmas.GromovWitten.VirtualClass.RingMatch

/-!
# Uniqueness of gluing

A curve with a map to the sphere that is glued from two polar maps is determined by them and their
roots, and it determines them up to isomorphism, a renumbering of the roots and roots of unity.

## Main definitions

* `GromovWitten.IsMapIso`: isomorphisms of nodal curves with maps.
* `GromovWitten.IsRootIso`: isomorphisms of polar maps with roots.

## Main results

* `GromovWitten.IsGlued.exists_isMapIso`: the glued curve is unique.
* `GromovWitten.IsGlued.exists_isRootIso`: the two sides are unique.
-/

open Function Set OnePoint Manifold Filter Topology StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

open VirtualClass

/-- A biholomorphism is an **isomorphism of nodal curves with maps** to `S`: it respects the nodes
and the maps. -/
def IsMapIso {n n' : ℕ} {C : NodalCurve n} {C' : NodalCurve n'} {S : Type*} (f : C.carrier → S)
    (f' : C'.carrier → S) (e : RiemannSurface.Biholomorph C.carrier C'.carrier) : Prop :=
  Sym2.map e.toEquiv '' C.nodePairs = C'.nodePairs ∧ ∀ x, f' (e.toEquiv x) = f x

/-- Stable maps without marked points are isomorphic if and only if their curves with maps are. -/
theorem equiv_iff_exists_isMapIso {g d : ℕ} {F F' : FixedMaps.StableMap g 0 d} :
    F ≈ F' ↔ ∃ e, IsMapIso F.toFun F'.toFun e :=
  exists_congr fun _ => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun i => i.elim0, h.2⟩⟩

section SameSides

variable {n : ℕ} {μ : Fin n → ℕ} {C C' : NodalCurve 0} {f : C.carrier → OnePoint ℂ}
  {f' : C'.carrier → OnePoint ℂ} {P Q : PolarMap μ} {R : ℝ} {D : Fin n → ℂ → P.curve.carrier}
  {E : Fin n → ℂ → Q.curve.carrier} {j : P.curve.carrier → C.carrier}
  {k : Q.curve.carrier → C.carrier} {j' : P.curve.carrier → C'.carrier}
  {k' : Q.curve.carrier → C'.carrier}

/-- The points `y` and `y'` of two glued curves come from the same point of one side. -/
def SameSource (P Q : PolarMap μ) (R : ℝ) (j : P.curve.carrier → C.carrier)
    (k : Q.curve.carrier → C.carrier) (j' : P.curve.carrier → C'.carrier)
    (k' : Q.curve.carrier → C'.carrier) (y : C.carrier) (y' : C'.carrier) : Prop :=
  (∃ x ∈ {x | P.toFun x ∈ sphereDisc R}, j x = y ∧ j' x = y') ∨
    ∃ x ∈ {x | Q.toFun x ∈ sphereDisc R}, k x = y ∧ k' x = y'

theorem SameSource.symm {y : C.carrier} {y' : C'.carrier} (h : SameSource P Q R j k j' k' y y') :
    SameSource P Q R j' k' j k y' y :=
  h.imp (fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩) fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩

theorem isGraphAt_sameSource (hR : 1 < R) (h : IsGlued f P Q R D E j k)
    (h' : IsGlued f' P Q R D E j' k') (y : C.carrier) :
    IsGraphAt (SameSource P Q R j k j' k') y := by
  rcases mem_sphereDisc_or hR (f y) with hy | hy
  · obtain ⟨x, hx, rfl⟩ := h.bijOn_left.surjOn hy
    exact (isGraphAt_of_parametrisation (P.isOpen_preimage R) hx (h.isLocalDiffeomorphAt_left x hx)
      ((h'.isLocalDiffeomorphAt_left x hx).mdifferentiableAt (by simp))).mono fun _ _ => Or.inl
  · obtain ⟨x, hx, rfl⟩ := h.bijOn_right.surjOn hy
    exact (isGraphAt_of_parametrisation (Q.isOpen_preimage R) hx (h.isLocalDiffeomorphAt_right x hx)
      ((h'.isLocalDiffeomorphAt_right x hx).mdifferentiableAt (by simp))).mono fun _ _ => Or.inr

theorem SameSource.unique (hR : 1 < R) (hD : P.IsRoots R D) (hE : Q.IsRoots R E)
    (h : IsGlued f P Q R D E j k) (h' : IsGlued f' P Q R D E j' k') {y : C.carrier}
    {y' z' : C'.carrier} (hy : SameSource P Q R j k j' k' y y')
    (hz : SameSource P Q R j k j' k' y z') : y' = z' := by
  have key : ∀ {x w}, P.toFun x ∈ sphereDisc R → Q.toFun w ∈ sphereDisc R → j x = k w →
      j' x = k' w := fun hx hw hxw => by
    obtain ⟨i, u, hu, rfl, rfl⟩ := h.exists_root hR hD hE hx hw hxw
    exact h'.apply_root i u hu.1 hu.2.1 hu.2.2
  rcases hy with ⟨x, hx, hxy, rfl⟩ | ⟨x, hx, hxy, rfl⟩ <;>
    rcases hz with ⟨w, hw, hwy, rfl⟩ | ⟨w, hw, hwy, rfl⟩
  · rw [h.bijOn_left.injOn hx hw (hxy.trans hwy.symm)]
  · exact key hx hw (hxy.trans hwy.symm)
  · exact (key hw hx (hwy.trans hxy.symm)).symm
  · rw [h.bijOn_right.injOn hx hw (hxy.trans hwy.symm)]

/-- **The glued curve is unique.**  Two curves that are glued from the same polar maps by the same
roots are isomorphic. -/
theorem IsGlued.exists_isMapIso (hR : 1 < R) (hD : P.IsRoots R D) (hE : Q.IsRoots R E)
    (h : IsGlued f P Q R D E j k) (h' : IsGlued f' P Q R D E j' k') :
    ∃ e : RiemannSurface.Biholomorph C.carrier C'.carrier, IsMapIso f f' e ∧
      (∀ x, P.toFun x ∈ sphereDisc R → e.toEquiv (j x) = j' x) ∧
      ∀ x, Q.toFun x ∈ sphereDisc R → e.toEquiv (k x) = k' x := by
  obtain ⟨e, he⟩ := exists_biholomorph_of_graph (isGraphAt_sameSource hR h h')
    (fun y => (isGraphAt_sameSource hR h' h y).mono fun _ _ => SameSource.symm)
    (fun x y x' y' hxy hxy' => ⟨fun hx => SameSource.unique hR hD hE h h' hxy (hx ▸ hxy'),
      fun hy => SameSource.unique hR hD hE h' h hxy.symm (hy ▸ hxy'.symm)⟩)
  have hj : ∀ x, P.toFun x ∈ sphereDisc R → e.toEquiv (j x) = j' x := fun x hx =>
    he _ _ (Or.inl ⟨x, hx, rfl, rfl⟩)
  have hk : ∀ x, Q.toFun x ∈ sphereDisc R → e.toEquiv (k x) = k' x := fun x hx =>
    he _ _ (Or.inr ⟨x, hx, rfl, rfl⟩)
  refine ⟨e, ⟨?_, fun y => ?_⟩, hj, hk⟩
  · rw [h.nodePairs_eq, h'.nodePairs_eq, image_union, image_image, image_image]
    refine congrArg₂ _ (image_congr fun z hz => ?_) (image_congr fun z hz => ?_)
    · exact (Sym2.map_map z).trans
        (Sym2.map_congr fun x hx => hj x (hD.mem_sphereDisc_of_mem hR hz hx))
    · exact (Sym2.map_map z).trans
        (Sym2.map_congr fun x hx => hk x (hE.mem_sphereDisc_of_mem hR hz hx))
  · rcases mem_sphereDisc_or hR (f y) with hy | hy
    · obtain ⟨x, hx, rfl⟩ := h.bijOn_left.surjOn hy
      rw [hj x hx, h'.apply_left x hx, h.apply_left x hx]
    · obtain ⟨x, hx, rfl⟩ := h.bijOn_right.surjOn hy
      rw [hk x hx, h'.apply_right x hx, h.apply_right x hx]

end SameSides

section SameMap

variable {n n' : ℕ} {μ : Fin n → ℕ} {μ' : Fin n' → ℕ} {C : NodalCurve 0}
  {f : C.carrier → OnePoint ℂ} {P Q : PolarMap μ} {P' Q' : PolarMap μ'} {R : ℝ}
  {D : Fin n → ℂ → P.curve.carrier} {E : Fin n → ℂ → Q.curve.carrier}
  {D' : Fin n' → ℂ → P'.curve.carrier} {E' : Fin n' → ℂ → Q'.curve.carrier}
  {j : P.curve.carrier → C.carrier} {k : Q.curve.carrier → C.carrier}
  {j' : P'.curve.carrier → C.carrier} {k' : Q'.curve.carrier → C.carrier} {σ : Fin n ≃ Fin n'}
  {ζ : Fin n → ℂ}

/-- The families `B` and `B'` of parameters of annuli differ by the renumbering `σ` and the roots of
unity `ζ i`. -/
structure IsTurned {X : Type*} (μ : Fin n → ℕ) (μ' : Fin n' → ℕ) (R : ℝ) (B : Fin n → ℂ → X)
    (B' : Fin n' → ℂ → X) (σ : Fin n ≃ Fin n') (ζ : Fin n → ℂ) : Prop where
  order_eq : ∀ i, μ' (σ i) = μ i
  pow_eq_one : ∀ i, ζ i ^ μ i = 1
  apply : ∀ i, ∀ u ∈ rootRing (μ i) R, B i u = B' (σ i) (ζ i * u)

/-- No branch of a polar map with roots lies over `R⁻¹ < |z|`. -/
theorem PolarMap.IsRoots.notMem_of_mem (hD : P.IsRoots R D) {z : Sym2 P.curve.carrier}
    (hz : z ∈ P.curve.nodePairs) {x : P.curve.carrier} (hx : x ∈ z) :
    sphereInv (P.toFun x) ∉ sphereDisc R := by
  obtain ⟨l, rfl⟩ := hz
  rcases Sym2.mem_iff.1 hx with rfl | rfl
  exacts [hD.toFun_branch (l, false), hD.toFun_branch (l, true)]

/-- The nodes of a glued curve on the left side. -/
theorem IsGlued.image_nodePairs (hR : 1 < R) (hD : P.IsRoots R D) (hE : Q.IsRoots R E)
    (h : IsGlued f P Q R D E j k) :
    Sym2.map j '' P.curve.nodePairs = {z ∈ C.nodePairs | ∀ y ∈ z, f y ∈ sphereDisc R} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨h.nodePairs_eq ▸ Or.inl ⟨z, hz, rfl⟩, fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.1 hy
    have hxR := hD.mem_sphereDisc_of_mem hR hz hx
    rwa [h.apply_left x hxR]
  · rintro z ⟨hz, hzf⟩
    rw [h.nodePairs_eq] at hz
    refine hz.resolve_right ?_
    rintro ⟨w, hw, rfl⟩
    obtain ⟨x, hx⟩ : ∃ x, x ∈ w := ⟨_, Sym2.out_fst_mem w⟩
    have h1 := hzf _ (Sym2.mem_map.2 ⟨x, hx, rfl⟩)
    rw [h.apply_right x (hE.mem_sphereDisc_of_mem hR hw hx)] at h1
    exact hE.notMem_of_mem hw hx h1

/-- The parts over the annulus of a glued curve. -/
theorem IsGlued.isRingCover (hR : 1 < R) (hD : P.IsRoots R D) (hE : Q.IsRoots R E)
    (h : IsGlued f P Q R D E j k) : IsRingCover f μ R fun i u => j (D i u) := by
  have hP : ∀ {i u}, u ∈ rootRing (μ i) R → P.toFun (D i u) ∈ sphereDisc R := fun hu =>
    (hD.toFun_mem_iff hR hu.1).2 hu
  refine ⟨fun i u hu => IsLocalDiffeomorphAt.comp 𝓘(ℂ) C.carrier (hD.isLocalDiffeomorphAt i u hu.1)
    (h.isLocalDiffeomorphAt_left _ (hP hu)), fun i u hu v hv huv =>
      hD.injOn i hu.1 hv.1 (h.bijOn_left.injOn (hP hu) (hP hv) huv), fun i l hil => ?_,
    fun i u hu => (h.apply_left _ (hP hu)).trans (hD.toFun_apply i u hu.1), fun x hx hx' => ?_,
    fun p hp hp' => ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
    exact disjoint_left.1 (hD.disjoint hil) ⟨u, hu.1, rfl⟩
      ⟨v, hv.1, h.bijOn_left.injOn (hP hv) (hP hu) huv⟩
  · obtain ⟨y, hy, rfl⟩ := h.bijOn_left.surjOn hx
    rw [h.apply_left y hy] at hx'
    obtain ⟨i, u, hu, rfl⟩ := hD.exists_ring hR hy hx'
    exact ⟨i, u, hu, rfl⟩
  · have hz : s((C.node p.1).1, (C.node p.1).2) ∈ C.nodePairs := ⟨p.1, rfl⟩
    have hpz : C.branch p ∈ s((C.node p.1).1, (C.node p.1).2) := by
      rcases p with ⟨l, _ | _⟩
      exacts [Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _]
    rw [h.nodePairs_eq] at hz
    rcases hz with ⟨z, hz, hzp⟩ | ⟨z, hz, hzp⟩ <;> rw [← hzp] at hpz <;>
      obtain ⟨x, hx, hxp⟩ := Sym2.mem_map.1 hpz
    · rw [← hxp, h.apply_left x (hD.mem_sphereDisc_of_mem hR hz hx)] at hp'
      exact hD.notMem_of_mem hz hx hp'
    · rw [← hxp, h.apply_right x (hE.mem_sphereDisc_of_mem hR hz hx)] at hp
      exact hE.notMem_of_mem hz hx hp

/-- Turned numbers stay in the annulus. -/
theorem mul_mem_rootRing {m : ℕ} {ξ u : ℂ} (hξ : ξ ^ m = 1) (hm : 0 < m) (hu : u ∈ rootRing m R) :
    ξ * u ∈ rootRing m R := by
  have h0 : ξ ≠ 0 := fun h => by simp [h, hm.ne'] at hξ
  refine ⟨(mul_mem_rootDisc hξ).2 hu.1, ?_, mul_ne_zero h0 hu.2.2⟩
  rw [mul_inv]
  exact (mul_mem_rootDisc (by rw [inv_pow, hξ, inv_one])).2 hu.2.1

theorem IsTurned.symm {X : Type*} {B : Fin n → ℂ → X} {B' : Fin n' → ℂ → X} (hμ : ∀ i, 0 < μ i)
    (h : IsTurned μ μ' R B B' σ ζ) :
    IsTurned μ' μ R B' B σ.symm fun i => (ζ (σ.symm i))⁻¹ := by
  refine ⟨fun i => ?_, fun i => ?_, fun i u hu => ?_⟩
  · rw [← h.order_eq, σ.apply_symm_apply]
  all_goals obtain ⟨i, rfl⟩ := σ.surjective i
  · rw [σ.symm_apply_apply, inv_pow, h.order_eq, h.pow_eq_one, inv_one]
  · rw [h.order_eq] at hu
    have h0 : ζ i ≠ 0 := fun h0 => by
      have h1 := h.pow_eq_one i
      simp [h0, (hμ i).ne'] at h1
    rw [σ.symm_apply_apply, h.apply i _ (mul_mem_rootRing (by
      rw [inv_pow, h.pow_eq_one, inv_one]) (hμ i) hu), mul_inv_cancel_left₀ h0]

/-- The points `x` and `x'` of two polar maps have the same image in `C`, or the same parameter on a
disc. -/
def SameImage (P : PolarMap μ) (P' : PolarMap μ') (R : ℝ) (D : Fin n → ℂ → P.curve.carrier)
    (D' : Fin n' → ℂ → P'.curve.carrier) (j : P.curve.carrier → C.carrier)
    (j' : P'.curve.carrier → C.carrier) (σ : Fin n ≃ Fin n') (ζ : Fin n → ℂ) (x : P.curve.carrier)
    (x' : P'.curve.carrier) : Prop :=
  (x ∈ {x | P.toFun x ∈ sphereDisc R} ∧ x' ∈ {x | P'.toFun x ∈ sphereDisc R} ∧ j x = j' x') ∨
    ∃ i, ∃ u ∈ rootDisc (μ i) R, D i u = x ∧ D' (σ i) (ζ i * u) = x'

theorem SameImage.symm (hμ : ∀ i, 0 < μ i)
    (ht : IsTurned μ μ' R (fun i u => j (D i u)) (fun i u => j' (D' i u)) σ ζ)
    {x : P.curve.carrier} {x' : P'.curve.carrier} (h : SameImage P P' R D D' j j' σ ζ x x') :
    SameImage P' P R D' D j' j σ.symm (fun i => (ζ (σ.symm i))⁻¹) x' x := by
  refine h.imp (fun h => ⟨h.2.1, h.1, h.2.2.symm⟩) ?_
  rintro ⟨i, u, hu, rfl, rfl⟩
  have h0 : ζ i ≠ 0 := fun h0 => by
    have h1 := ht.pow_eq_one i
    simp [h0, (hμ i).ne'] at h1
  refine ⟨σ i, ζ i * u, ?_, rfl, ?_⟩
  · rw [ht.order_eq]
    exact (mul_mem_rootDisc (ht.pow_eq_one i)).2 hu
  · simp only [σ.symm_apply_apply, inv_mul_cancel_left₀ h0]

theorem isGraphAt_sameImage (hR : 1 < R) (hD : P.IsRoots R D) (hD' : P'.IsRoots R D')
    (h : IsGlued f P Q R D E j k) (h' : IsGlued f P' Q' R D' E' j' k')
    (ht : IsTurned μ μ' R (fun i u => j (D i u)) (fun i u => j' (D' i u)) σ ζ)
    (x : P.curve.carrier) : IsGraphAt (SameImage P P' R D D' j j' σ ζ) x := by
  rcases mem_sphereDisc_or hR (P.toFun x) with hx | hx
  · obtain ⟨x', hx', hxx'⟩ := h'.bijOn_left.surjOn
      (show f (j x) ∈ sphereDisc R by rwa [h.apply_left x hx])
    exact (isGraphAt_of_apply_eq (P.isOpen_preimage R) (P'.isOpen_preimage R) hx hx'
      ((h.isLocalDiffeomorphAt_left x hx).mdifferentiableAt (by simp))
      (h'.isLocalDiffeomorphAt_left x' hx') hxx'.symm).mono fun _ _ => Or.inl
  · obtain ⟨i, u, hu, rfl⟩ := hD.exists_apply_eq x hx
    refine (isGraphAt_of_parametrisation (q := fun u => D' (σ i) (ζ i * u))
      (isOpen_rootDisc (μ i) R) hu (hD.isLocalDiffeomorphAt i u hu) ?_).mono
        fun _ _ h => Or.inr ⟨i, h⟩
    have hu' : ζ i * u ∈ rootDisc (μ' (σ i)) R := by
      rw [ht.order_eq]
      exact (mul_mem_rootDisc (ht.pow_eq_one i)).2 hu
    exact MDifferentiableAt.comp (I' := 𝓘(ℂ)) u
      ((hD'.isLocalDiffeomorphAt _ _ hu').mdifferentiableAt (by simp))
        (mdifferentiableAt_iff_differentiableAt.2 (by fun_prop))

theorem SameImage.unique (hR : 1 < R) (hD : P.IsRoots R D) (hD' : P'.IsRoots R D')
    (h' : IsGlued f P' Q' R D' E' j' k')
    (ht : IsTurned μ μ' R (fun i u => j (D i u)) (fun i u => j' (D' i u)) σ ζ)
    {x : P.curve.carrier} {x' z' : P'.curve.carrier} (hx : SameImage P P' R D D' j j' σ ζ x x')
    (hz : SameImage P P' R D D' j j' σ ζ x z') : x' = z' := by
  have key : ∀ {i u} {x' : P'.curve.carrier}, u ∈ rootDisc (μ i) R →
      P.toFun (D i u) ∈ sphereDisc R → P'.toFun x' ∈ sphereDisc R → j (D i u) = j' x' →
        x' = D' (σ i) (ζ i * u) := fun {i u x'} hu hx hx' hux' => by
    have hu' := (hD.toFun_mem_iff hR hu).1 hx
    have hu1 : ζ i * u ∈ rootRing (μ' (σ i)) R := by
      rw [ht.order_eq]
      exact mul_mem_rootRing (ht.pow_eq_one i) (hD.pos hR i) hu'
    exact h'.bijOn_left.injOn hx' ((hD'.toFun_mem_iff hR hu1.1).2 hu1)
      (hux'.symm.trans (ht.apply i u hu'))
  rcases hx with ⟨hx, hx', hxx'⟩ | ⟨i, u, hu, hux, rfl⟩ <;>
    rcases hz with ⟨hz, hz', hxz'⟩ | ⟨l, v, hv, hvx, rfl⟩
  · exact h'.bijOn_left.injOn hx' hz' (hxx'.symm.trans hxz')
  · subst hvx
    exact key hv hx hx' hxx'
  · subst hux
    exact (key hu hz hz' hxz').symm
  · obtain rfl : i = l := by
      by_contra hil
      exact disjoint_left.1 (hD.disjoint hil) ⟨u, hu, hux⟩ ⟨v, hv, hvx⟩
    rw [hD.injOn i hu hv (hux.trans hvx.symm)]

/-- A biholomorphism `a` is an **isomorphism of polar maps with roots**: it respects the nodes and
the maps, and it takes the root `D i` to the root `D' (σ i)` turned by `ζ i`. -/
structure IsRootIso (P : PolarMap μ) (P' : PolarMap μ') (R : ℝ) (D : Fin n → ℂ → P.curve.carrier)
    (D' : Fin n' → ℂ → P'.curve.carrier) (σ : Fin n ≃ Fin n') (ζ : Fin n → ℂ)
    (a : RiemannSurface.Biholomorph P.curve.carrier P'.curve.carrier) : Prop where
  isMapIso : IsMapIso P.toFun P'.toFun a
  apply_root : ∀ i, ∀ u ∈ rootDisc (μ i) R, a.toEquiv (D i u) = D' (σ i) (ζ i * u)

theorem injOn_sym2Map {α β : Type*} {g : α → β} {S : Set α} (h : InjOn g S) :
    InjOn (Sym2.map g) {z | ∀ x ∈ z, x ∈ S} := by
  intro z hz w hw hzw
  induction z with | _ x y
  induction w with | _ x' y'
  simp only [mem_ofPred, Sym2.mem_iff, forall_eq_or_imp, forall_eq] at hz hw
  simp only [Sym2.map_mk, Sym2.eq_iff] at hzw ⊢
  exact hzw.imp (fun h1 => ⟨h hz.1 hw.1 h1.1, h hz.2 hw.2 h1.2⟩) fun h1 =>
    ⟨h hz.1 hw.2 h1.1, h hz.2 hw.1 h1.2⟩

/-- One side of a glued curve is unique. -/
theorem IsGlued.exists_isRootIso_left (hR : 1 < R) (hD : P.IsRoots R D) (hE : Q.IsRoots R E)
    (hD' : P'.IsRoots R D') (hE' : Q'.IsRoots R E') (h : IsGlued f P Q R D E j k)
    (h' : IsGlued f P' Q' R D' E' j' k')
    (ht : IsTurned μ μ' R (fun i u => j (D i u)) (fun i u => j' (D' i u)) σ ζ) :
    ∃ a, IsRootIso P P' R D D' σ ζ a ∧ ∀ x, P.toFun x ∈ sphereDisc R → j' (a.toEquiv x) = j x := by
  have hμ := hD.pos hR
  have ht' := ht.symm hμ
  obtain ⟨a, ha⟩ := exists_biholomorph_of_graph (isGraphAt_sameImage hR hD hD' h h' ht)
    (fun y => (isGraphAt_sameImage hR hD' hD h' h ht' y).mono fun x' x hx => by
      simpa using hx.symm (hD'.pos hR) ht')
    (fun x y x' y' hxy hxy' => ⟨fun hx => SameImage.unique hR hD hD' h' ht hxy (hx ▸ hxy'),
      fun hy => SameImage.unique hR hD' hD h ht' (hxy.symm hμ ht) (hy ▸ hxy'.symm hμ ht)⟩)
  have haj : ∀ x, P.toFun x ∈ sphereDisc R →
      P'.toFun (a.toEquiv x) ∈ sphereDisc R ∧ j' (a.toEquiv x) = j x := fun x hx => by
    obtain ⟨x', hx', hxx'⟩ := h'.bijOn_left.surjOn
      (show f (j x) ∈ sphereDisc R by rwa [h.apply_left x hx])
    rw [ha x x' (Or.inl ⟨hx, hx', hxx'.symm⟩)]
    exact ⟨hx', hxx'⟩
  have haD : ∀ i, ∀ u ∈ rootDisc (μ i) R, a.toEquiv (D i u) = D' (σ i) (ζ i * u) := fun i u hu =>
    ha _ _ (Or.inr ⟨i, u, hu, rfl, rfl⟩)
  refine ⟨a, ⟨⟨?_, fun x => ?_⟩, haD⟩, fun x hx => (haj x hx).2⟩
  · refine (injOn_sym2Map h'.bijOn_left.injOn).image_eq_image_iff ?_ ?_ |>.1 ?_
    · rintro _ ⟨z, hz, rfl⟩ y hy
      obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.1 hy
      exact (haj x (hD.mem_sphereDisc_of_mem hR hz hx)).1
    · exact fun z hz x hx => hD'.mem_sphereDisc_of_mem hR hz hx
    · rw [h'.image_nodePairs hR hD' hE', ← h.image_nodePairs hR hD hE, image_image]
      exact image_congr fun z hz => (Sym2.map_map z).trans
        (Sym2.map_congr fun x hx => (haj x (hD.mem_sphereDisc_of_mem hR hz hx)).2)
  · rcases mem_sphereDisc_or hR (P.toFun x) with hx | hx
    · rw [← h'.apply_left _ (haj x hx).1, (haj x hx).2, h.apply_left x hx]
    · obtain ⟨i, u, hu, rfl⟩ := hD.exists_apply_eq x hx
      rw [haD i u hu, hD.toFun_apply i u hu, hD'.toFun_apply, ht.order_eq, mul_pow, ht.pow_eq_one,
        one_mul]
      rw [ht.order_eq]
      exact (mul_mem_rootDisc (ht.pow_eq_one i)).2 hu

/-- **The sides of a glued curve are unique.**  If a curve with a map is glued from two pairs of
polar maps, the pairs are isomorphic, and the roots differ by a renumbering and by roots of
unity. -/
theorem IsGlued.exists_isRootIso (hR : 1 < R) (hD : P.IsRoots R D) (hE : Q.IsRoots R E)
    (hD' : P'.IsRoots R D') (hE' : Q'.IsRoots R E') (h : IsGlued f P Q R D E j k)
    (h' : IsGlued f P' Q' R D' E' j' k') :
    ∃ (σ : Fin n ≃ Fin n') (ζ : Fin n → ℂ), (∀ i, μ' (σ i) = μ i) ∧ (∀ i, ζ i ^ μ i = 1) ∧
      (∃ a, IsRootIso P P' R D D' σ ζ a ∧
        ∀ x, P.toFun x ∈ sphereDisc R → j' (a.toEquiv x) = j x) ∧
      ∃ b, IsRootIso Q Q' R E E' σ (fun i => (ζ i)⁻¹) b ∧
        ∀ x, Q.toFun x ∈ sphereDisc R → k' (b.toEquiv x) = k x := by
  obtain ⟨σ, hσ, ζ, hζ, ht⟩ := (h.isRingCover hR hD hE).exists_match hR (hD.pos hR) (hD'.pos hR)
    (h'.isRingCover hR hD' hE')
  refine ⟨σ, ζ, hσ, hζ, h.exists_isRootIso_left hR hD hE hD' hE' h' ⟨hσ, hζ, ht⟩,
    h.symm.exists_isRootIso_left hR hE hD hE' hD' h'.symm ⟨hσ, fun i => ?_, fun i u hu => ?_⟩⟩
  · rw [inv_pow, hζ, inv_one]
  · have hu' := inv_mem_rootRing hu
    have h1 : ζ i * u⁻¹ ∈ rootRing (μ' (σ i)) R := by
      rw [hσ]
      exact mul_mem_rootRing (hζ i) (hD.pos hR i) hu'
    have h2 := (h.apply_root i u⁻¹ hu'.1 hu'.2.1 hu'.2.2).symm.trans
      ((ht i u⁻¹ hu').trans (h'.apply_root (σ i) _ h1.1 h1.2.1 h1.2.2))
    rwa [mul_inv, inv_inv] at h2

end SameMap

section Iso

variable {n n' : ℕ} {μ : Fin n → ℕ} {μ' : Fin n' → ℕ} {C C' : NodalCurve 0}
  {f : C.carrier → OnePoint ℂ} {f' : C'.carrier → OnePoint ℂ} {P Q : PolarMap μ}
  {P' Q' : PolarMap μ'} {R : ℝ} {D : Fin n → ℂ → P.curve.carrier} {E : Fin n → ℂ → Q.curve.carrier}
  {D' : Fin n' → ℂ → P'.curve.carrier} {E' : Fin n' → ℂ → Q'.curve.carrier}
  {j : P.curve.carrier → C.carrier} {k : Q.curve.carrier → C.carrier}
  {j' : P'.curve.carrier → C'.carrier} {k' : Q'.curve.carrier → C'.carrier}

theorem isLocalDiffeomorphAt_biholomorph {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
    (e : RiemannSurface.Biholomorph X Y) (x : X) :
    IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω e.toEquiv x :=
  isLocalDiffeomorphAt_of_injOn isOpen_univ e.mdifferentiable_toFun.mdifferentiableOn
    e.toEquiv.injective.injOn (mem_univ x)

/-- A glued curve is glued over every smaller annulus. -/
theorem IsGlued.mono {R' : ℝ} (hR' : R' ≤ R) (h : IsGlued f P Q R D E j k) :
    IsGlued f P Q R' D E j k := by
  have h1 : ∀ {m u}, u ∈ rootDisc m R' → u ∈ rootDisc m R := fun hu => lt_of_lt_of_le hu hR'
  have h2 : ∀ {q}, q ∈ sphereDisc R' → q ∈ sphereDisc R := fun hq =>
    image_mono (Metric.ball_subset_ball hR') hq
  refine ⟨fun x hx => h.isLocalDiffeomorphAt_left x (h2 hx),
    fun x hx => h.isLocalDiffeomorphAt_right x (h2 hx),
    ⟨fun x hx => ?_, h.bijOn_left.injOn.mono fun x => h2, fun y hy => ?_⟩,
    ⟨fun x hx => ?_, h.bijOn_right.injOn.mono fun x => h2, fun y hy => ?_⟩,
    fun x hx => h.apply_left x (h2 hx), fun x hx => h.apply_right x (h2 hx),
    fun i u hu hu' h0 => h.apply_root i u (h1 hu) (h1 hu') h0, h.nodePairs_eq⟩
  · rwa [mem_ofPred, h.apply_left x (h2 hx)]
  · obtain ⟨x, hx, rfl⟩ := h.bijOn_left.surjOn (h2 hy)
    rw [mem_ofPred, h.apply_left x hx] at hy
    exact ⟨x, hy, rfl⟩
  · rwa [mem_ofPred, h.apply_right x (h2 hx), sphereInv_sphereInv]
  · obtain ⟨x, hx, rfl⟩ := h.bijOn_right.surjOn (h2 hy)
    rw [mem_ofPred, h.apply_right x hx, sphereInv_sphereInv] at hy
    exact ⟨x, hy, rfl⟩

/-- An isomorphic curve is glued from the same polar maps. -/
theorem IsGlued.comp_isMapIso (h : IsGlued f P Q R D E j k)
    {e : RiemannSurface.Biholomorph C.carrier C'.carrier} (he : IsMapIso f f' e) :
    IsGlued f' P Q R D E (e.toEquiv ∘ j) (e.toEquiv ∘ k) where
  isLocalDiffeomorphAt_left x hx := IsLocalDiffeomorphAt.comp 𝓘(ℂ) C'.carrier
    (h.isLocalDiffeomorphAt_left x hx) (isLocalDiffeomorphAt_biholomorph e _)
  isLocalDiffeomorphAt_right x hx := IsLocalDiffeomorphAt.comp 𝓘(ℂ) C'.carrier
    (h.isLocalDiffeomorphAt_right x hx) (isLocalDiffeomorphAt_biholomorph e _)
  bijOn_left := BijOn.comp (e.toEquiv.bijOn fun y => by simp [he.2]) h.bijOn_left
  bijOn_right := BijOn.comp (e.toEquiv.bijOn fun y => by simp [he.2]) h.bijOn_right
  apply_left x hx := (he.2 _).trans (h.apply_left x hx)
  apply_right x hx := (he.2 _).trans (h.apply_right x hx)
  apply_root i u hu hu' h0 := congrArg e.toEquiv (h.apply_root i u hu hu' h0)
  nodePairs_eq := by
    rw [← he.1, h.nodePairs_eq, image_union, image_image, image_image]
    simp only [Sym2.map_map]

/-- A curve is glued from isomorphic polar maps. -/
theorem IsGlued.comp_isRootIso (h' : IsGlued f' P' Q' R D' E' j' k') {σ : Fin n ≃ Fin n'}
    {ζ : Fin n → ℂ} (hσ : ∀ i, μ' (σ i) = μ i) (hζ : ∀ i, ζ i ^ μ i = 1) (hμ : ∀ i, 0 < μ i)
    {a : RiemannSurface.Biholomorph P.curve.carrier P'.curve.carrier}
    (ha : IsRootIso P P' R D D' σ ζ a)
    {b : RiemannSurface.Biholomorph Q.curve.carrier Q'.curve.carrier}
    (hb : IsRootIso Q Q' R E E' σ (fun i => (ζ i)⁻¹) b) :
    IsGlued f' P Q R D E (j' ∘ a.toEquiv) (k' ∘ b.toEquiv) where
  isLocalDiffeomorphAt_left x hx := IsLocalDiffeomorphAt.comp 𝓘(ℂ) C'.carrier
    (isLocalDiffeomorphAt_biholomorph a x)
      (h'.isLocalDiffeomorphAt_left _ (by rwa [ha.isMapIso.2]))
  isLocalDiffeomorphAt_right x hx := IsLocalDiffeomorphAt.comp 𝓘(ℂ) C'.carrier
    (isLocalDiffeomorphAt_biholomorph b x)
      (h'.isLocalDiffeomorphAt_right _ (by rwa [hb.isMapIso.2]))
  bijOn_left := h'.bijOn_left.comp (a.toEquiv.bijOn fun y => by simp [ha.isMapIso.2])
  bijOn_right := h'.bijOn_right.comp (b.toEquiv.bijOn fun y => by simp [hb.isMapIso.2])
  apply_left x hx := (h'.apply_left _ (by rwa [ha.isMapIso.2])).trans (ha.isMapIso.2 x)
  apply_right x hx := (h'.apply_right _ (by rwa [hb.isMapIso.2])).trans
    (congrArg sphereInv (hb.isMapIso.2 x))
  apply_root i u hu hu' h0 := by
    have h1 : ζ i * u ∈ rootRing (μ' (σ i)) R := by
      rw [hσ]
      exact mul_mem_rootRing (hζ i) (hμ i) ⟨hu, hu', h0⟩
    rw [comp_apply, comp_apply, ha.apply_root i u hu, hb.apply_root i u⁻¹ hu',
      h'.apply_root _ _ h1.1 h1.2.1 h1.2.2, mul_inv]
  nodePairs_eq := by
    rw [h'.nodePairs_eq, ← ha.isMapIso.1, ← hb.isMapIso.1, image_image, image_image]
    simp only [Sym2.map_map]

end Iso

end GromovWitten
