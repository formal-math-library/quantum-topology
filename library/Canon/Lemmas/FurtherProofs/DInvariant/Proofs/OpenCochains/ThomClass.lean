import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.OpenCochains.SectionClass

/-!
# The Thom class of a complex line bundle

A map `q : W → B` with a countable atlas of charts `U × ℂ ≃ q⁻¹(U)` that change by non-zero
scalars on each fibre and take `U × ℂ^×` onto the part over `U` of a subset `D` of `W` has exactly
one class in `H^2(W, D)` that restricts to the class of the origin on every fibre, and the
product with a representative of it is an isomorphism `H^n(B) ≅ H^(n + 2)(W, D)`.

## Main definitions

* `OpenCochains.LineAtlas q D`: such an atlas.
* `FurtherProofs.DInvariant.OpenCochains.LineAtlas.thomClass`: the class.

## Main results

* `FurtherProofs.DInvariant.OpenCochains.LineAtlas.existsUnique_thomClass`.
* `FurtherProofs.DInvariant.OpenCochains.LineAtlas.isExactAt_cone_thomHom`: the Thom isomorphism.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set

namespace FurtherProofs.DInvariant.OpenCochains

open _root_.OpenCochains

open FurtherProofs.DInvariant

variable {R : Type} [CommRing R] {B W : Type} [TopologicalSpace B] [TopologicalSpace W]

/-- The composite of a restriction with a restriction to the whole of the smaller base. -/
def CochainSystem.Restriction.trans {B' : Type} [TopologicalSpace B'] {S : CochainSystem.{0, 0} R B}
    {S' S'' : CochainSystem.{0, 0} R B'} {U : Set B} (r : CochainSystem.Restriction S S' U)
    (r' : CochainSystem.Restriction S' S'' univ) : CochainSystem.Restriction S S'' U where
  res n := (r'.res n).comp (r.res n)
  res_d n x := by rw [LinearMap.comp_apply, r.res_d, r'.res_d]; rfl
  surjective n := (r'.surjective n).comp (r.surjective n)
  mem_iff n x := (r'.mem_iff n _).trans (r.mem_iff n x)

/-- An atlas of a complex line bundle `q : W → B` with `D` the points off the zero section. -/
structure LineAtlas (q : C(W, B)) (D : Set W) where
  /-- The domains of the charts. -/
  U : ℕ → Set B
  isOpen : ∀ i, IsOpen (U i)
  cover : ⋃ i, U i = univ
  /-- The charts. -/
  chart : ∀ i, ↥(U i) × ℂ ≃ₜ ↥(q ⁻¹' U i)
  proj_chart : ∀ i p, q (chart i p).1 = p.1.1
  mem_iff : ∀ i p, (chart i p).1 ∈ D ↔ p.2 ≠ 0
  change : ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j), ∃ g : ℂ, g ≠ 0 ∧
    ∀ z, (chart j (⟨x, hj⟩, z)).1 = (chart i (⟨x, hi⟩, g * z)).1

namespace LineAtlas

variable {q : C(W, B)} {D : Set W} (A : LineAtlas q D)

/-- The fibre at a point, in a chart. -/
noncomputable def fibre (i : ℕ) (x : ↥(A.U i)) : C(ℂ, W) :=
  ⟨fun z => (A.chart i (x, z)).1, by fun_prop⟩

/-- A fibre lies over its point. -/
theorem proj_fibre (i : ℕ) (x : ↥(A.U i)) (z : ℂ) : q (A.fibre i x z) = x.1 :=
  A.proj_chart i (x, z)

/-- A fibre respects the points off the zero section. -/
theorem mapsTo_fibre (i : ℕ) (x : ↥(A.U i)) : MapsTo (A.fibre i x) ({0}ᶜ : Set ℂ) D :=
  fun _ hz => (A.mem_iff i _).2 hz

section Chart

variable {V : Set B} {i : ℕ} (hV : V ⊆ A.U i)

/-- A chart sends the part over a subset into the part over it. -/
theorem chart_mem (p : ↥V × ℂ) : (A.chart i (⟨p.1.1, hV p.1.2⟩, p.2)).1 ∈ q ⁻¹' V := by
  change q _ ∈ V
  rw [A.proj_chart]
  exact p.1.2

/-- The chart over a subset of a domain. -/
noncomputable def chartOn : ↥V × ℂ ≃ₜ ↥(q ⁻¹' V) where
  toFun p := ⟨(A.chart i (⟨p.1.1, hV p.1.2⟩, p.2)).1, A.chart_mem hV p⟩
  invFun y := (⟨((A.chart i).symm ⟨y.1, hV y.2⟩).1.1, by
    rw [← A.proj_chart i, Homeomorph.apply_symm_apply]
    exact y.2⟩, ((A.chart i).symm ⟨y.1, hV y.2⟩).2)
  left_inv p := by
    have e : (A.chart i).symm ⟨(A.chart i (⟨p.1.1, hV p.1.2⟩, p.2)).1,
        hV (A.chart_mem hV p)⟩ = (⟨p.1.1, hV p.1.2⟩, p.2) :=
      (A.chart i).symm_apply_apply _
    exact Prod.ext (Subtype.ext (congrArg (fun t : ↥(A.U i) × ℂ => t.1.1) e))
      (congrArg (fun t : ↥(A.U i) × ℂ => t.2) e)
  right_inv y := Subtype.ext <| by
    change (A.chart i (⟨((A.chart i).symm ⟨y.1, hV y.2⟩).1.1, _⟩, _)).1 = y.1
    rw [Homeomorph.apply_symm_apply]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The chart lies over the subset. -/
theorem overMap_chartOn (p : ↥V × ℂ) : overMap q V (A.chartOn hV p) = p.1 :=
  Subtype.ext (A.proj_chart i _)

/-- The chart sends the points off the zero section onto the part of `D`. -/
theorem preimage_chartOn :
    offSection ↥V = A.chartOn hV ⁻¹' (Subtype.val ⁻¹' D) :=
  Set.ext fun p => (A.mem_iff i (⟨p.1.1, hV p.1.2⟩, p.2)).symm

variable (R) in
/-- Restriction to a chart. -/
noncomputable def chartRestriction :
    CochainSystem.Restriction (pair R q D)
      (pair R (⟨Prod.fst, continuous_fst⟩ : C(↥V × ℂ, ↥V)) (offSection ↥V)) V :=
  (pairRestriction q D V).trans
    (homeomorphRestriction (f := overMap q V) (h := A.chartOn hV) (A.preimage_chartOn hV))

/-- Restriction to a chart, on cochains. -/
theorem chartRestriction_res (n : ℕ) (x : relativeCochains R W R D n) :
    ((A.chartRestriction R hV).res n x).1 = singularCochainMap R R n
      ((subsetInclusion (q ⁻¹' V)).comp (A.chartOn hV : C(↥V × ℂ, ↥(q ⁻¹' V)))) x.1 := by
  rw [singularCochainMap_comp]
  rfl

/-- The fibres of a chart. -/
theorem fibre_eq_comp (x : ↥V) :
    A.fibre i ⟨x.1, hV x.2⟩ = ((subsetInclusion (q ⁻¹' V)).comp
      (A.chartOn hV : C(↥V × ℂ, ↥(q ⁻¹' V)))).comp (fibreInclusion x) :=
  rfl

end Chart

/-- Pull-back to a fibre of a cochain, up to coboundaries, is a given cochain of the plane. -/
def FibreEq (V : Set B) (a : relativeCochains R W R D 2) (w : singularCochain ℂ R 2) : Prop :=
  ∀ (i : ℕ) (x : ↥(A.U i)), x.1 ∈ V →
    singularCochainMap R R 2 (A.fibre i x) a.1 - w ∈
      relativeCoboundaries R ℂ R ({0}ᶜ : Set ℂ) 2

variable {A}

/-- A cochain vanishing over `V` is zero on the fibres over `V`. -/
theorem singularCochainMap_fibre_eq_zero {V : Set B} {n : ℕ} {x : relativeCochains R W R D n}
    (hx : x ∈ pairVanish R q D V n) {i : ℕ} {b : ↥(A.U i)} (hb : b.1 ∈ V) :
    singularCochainMap R R n (A.fibre i b) x.1 = 0 :=
  funext fun s => mem_pairVanish_iff.1 hx _ fun t => by
    rw [mem_preimage]
    change q (A.fibre i b (SingularSimplex.toMap s t)) ∈ V
    rw [A.proj_fibre]
    exact hb

/-- The fibre condition passes to cochains that differ by a coboundary over the subset. -/
theorem FibreEq.congr {V : Set B} {a b : relativeCochains R W R D 2} {w : singularCochain ℂ R 2}
    (h : A.FibreEq V a w) {y : relativeCochains R W R D 1}
    (hy : b - (a + pairD R D 1 y) ∈ pairVanish R q D V 2) : A.FibreEq V b w := fun i x hx => by
  have e : singularCochainMap R R 2 (A.fibre i x)
      (b.1 - (a.1 + singularCoboundary R W R 1 y.1)) = 0 :=
    singularCochainMap_fibre_eq_zero hy hx
  rw [map_sub, map_add, sub_eq_zero] at e
  rw [e, add_sub_right_comm, singularCochainMap_singularCoboundary]
  exact add_mem (h i x hx) (mem_relativeCoboundaries_succ_iff.2
    ⟨_, singularCochainMap_mem_relativeCochains_of_mapsTo R R 1 _ (A.mapsTo_fibre i x) y.2, rfl⟩)

/-- The fibre condition on a smaller subset. -/
theorem FibreEq.mono {U V : Set B} {a : relativeCochains R W R D 2} {w : singularCochain ℂ R 2}
    (h : A.FibreEq V a w) (hUV : U ⊆ V) : A.FibreEq U a w := fun i x hx => h i x (hUV hx)

/-- The fibre condition on a union. -/
theorem FibreEq.union {U V : Set B} {a : relativeCochains R W R D 2}
    {w : singularCochain ℂ R 2} (hU : A.FibreEq U a w) (hV : A.FibreEq V a w) :
    A.FibreEq (U ∪ V) a w := fun i x hx => hx.elim (hU i x) (hV i x)

/-- The difference of two cochains with the same fibres is zero on the fibres. -/
theorem FibreEq.sub {V : Set B} {a b : relativeCochains R W R D 2} {w : singularCochain ℂ R 2}
    (ha : A.FibreEq V a w) (hb : A.FibreEq V b w) : A.FibreEq V (a - b) 0 := fun i x hx => by
  change singularCochainMap R R 2 (A.fibre i x) (a.1 - b.1) - 0 ∈ _
  rw [sub_zero, map_sub, ← sub_sub_sub_cancel_right _ _ w]
  exact sub_mem (ha i x hx) (hb i x hx)

/-- The fibre condition in one chart gives it in every chart. -/
theorem fibreEq_of_chart {V : Set B} {i : ℕ} (hV : V ⊆ A.U i) {a : relativeCochains R W R D 2}
    {w : singularCochain ℂ R 2}
    (hw : ∀ g : ℂ, g ≠ 0 →
      singularCochainMap R R 2 (scalarMap g) w - w ∈ relativeCoboundaries R ℂ R ({0}ᶜ : Set ℂ) 2)
    (h : ∀ x : ↥V, singularCochainMap R R 2 (A.fibre i ⟨x.1, hV x.2⟩) a.1 - w ∈
      relativeCoboundaries R ℂ R ({0}ᶜ : Set ℂ) 2) : A.FibreEq V a w := fun j x hx => by
  obtain ⟨g, hg, hc⟩ := A.change i j x.1 (hV hx) x.2
  have e : A.fibre j x = (A.fibre i ⟨x.1, hV hx⟩).comp (scalarMap g) := ContinuousMap.ext hc
  rw [e, singularCochainMap_comp, LinearMap.comp_apply]
  obtain ⟨y, hy, hyd⟩ := mem_relativeCoboundaries_succ_iff.1 (h ⟨x.1, hx⟩)
  rw [← sub_add_sub_cancel (singularCochainMap R R 2 (scalarMap g) _)
    (singularCochainMap R R 2 (scalarMap g) w) w, ← map_sub]
  refine add_mem (mem_relativeCoboundaries_succ_iff.2
    ⟨_, singularCochainMap_mem_relativeCochains_of_mapsTo R R 1 _ (mapsTo_scalarMap hg) hy, ?_⟩)
    (hw g hg)
  rw [← hyd, singularCochainMap_singularCoboundary]

variable (A) (w₀ : relativeCocycles R ℂ R ({0}ᶜ : Set ℂ) 2)

/-- The properties over a subset that glue. -/
def Good (V : Set B) : Prop :=
  (pair R q D).IsExactAt V 0 ∧ (pair R q D).IsExactAt V 1 ∧
    (∀ x : relativeCochains R W R D 2, pairD R D 2 x ∈ pairVanish R q D V 3 → A.FibreEq V x 0 →
      ∃ y, x - pairD R D 1 y ∈ pairVanish R q D V 2) ∧
    ∃ a : relativeCochains R W R D 2, pairD R D 2 a ∈ pairVanish R q D V 3 ∧
      A.FibreEq V a w₀.1

variable {A}

/-- The properties glue on a union. -/
theorem good_union {U V : Set B} (hU : IsOpen U) (hV : IsOpen V) (h₁ : A.Good w₀ U)
    (h₂ : A.Good w₀ V) (h₃ : A.Good w₀ (U ∩ V)) : A.Good w₀ (U ∪ V) := by
  obtain ⟨u0, u1, uq, a, ha, haw⟩ := h₁
  obtain ⟨v0, v1, vq, b, hb, hbw⟩ := h₂
  obtain ⟨i0, i1, iq, -⟩ := h₃
  refine ⟨CochainSystem.isExactAt_union hU hV 0 u0 v0 (fun m hm => absurd hm (by omega)),
    CochainSystem.isExactAt_union hU hV 1 u1 v1 (fun m hm => by
      obtain rfl : m = 0 := by omega
      exact i0), fun x hx hx0 => ?_, ?_⟩
  · obtain ⟨y₁, hy₁⟩ := uq x ((pair R q D).mono subset_union_left _ hx)
      (hx0.mono subset_union_left)
    obtain ⟨y₂, hy₂⟩ := vq x ((pair R q D).mono subset_union_right _ hx)
      (hx0.mono subset_union_right)
    exact CochainSystem.exists_primitive_union hU hV i1 hx hy₁ hy₂
  · obtain ⟨z, hz⟩ := iq (a - b) (by
        rw [map_sub]
        exact sub_mem ((pair R q D).mono inter_subset_left _ ha)
          ((pair R q D).mono inter_subset_right _ hb))
      ((haw.mono inter_subset_left).sub (hbw.mono inter_subset_right))
    obtain ⟨x, hx, hxa, hxb⟩ := CochainSystem.exists_cocycle_union (S := pair R q D) hU hV (n := 1)
      ha hb hz
    exact ⟨x, hx, (haw.congr (y := 0) (by rwa [map_zero, add_zero])).union
      (hbw.congr (y := z) hxb)⟩

/-- The properties glue on an increasing union. -/
theorem good_iUnion {V : ℕ → Set B} (hm : Monotone V) (hV : ∀ k, IsOpen (V k))
    (h : ∀ k, A.Good w₀ (V k)) : A.Good w₀ (⋃ k, V k) := by
  refine ⟨CochainSystem.isExactAt_iUnion hm hV 0 (fun k => (h k).1)
      (fun m hm => absurd hm (by omega)),
    CochainSystem.isExactAt_iUnion hm hV 1 (fun k => (h k).2.1) (fun m hm => by
      obtain rfl : m = 0 := by omega
      exact fun k => (h k).1), fun x hx hx0 => ?_, ?_⟩
  · choose y hy using fun k => (h k).2.2.1 x ((pair R q D).mono (subset_iUnion V k) _ hx)
      (hx0.mono (subset_iUnion V k))
    exact CochainSystem.exists_primitive_iUnion hm hV (fun k => (h k).2.1) y hy
  · choose a ha haw using fun k => (h k).2.2.2
    obtain ⟨x, hx, hxa⟩ := CochainSystem.exists_cocycle_iUnion (S := pair R q D) hm hV (n := 1) a ha
      fun k => (h k).2.2.1 (a (k + 1) - a k) (by
          rw [map_sub]
          exact sub_mem ((pair R q D).mono (hm k.le_succ) _ (ha (k + 1))) (ha k))
        (((haw (k + 1)).mono (hm k.le_succ)).sub (haw k))
    refine ⟨x, hx, fun i b hb => ?_⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hb
    obtain ⟨z, hz⟩ := hxa k
    exact ((haw k).congr (y := z) (by rwa [← sub_sub])) i b hk

variable (A) (hw : (Submodule.Quotient.mk w₀ : relativeCohomology R ℂ R ({0}ᶜ : Set ℂ) 2) =
  complexClass R)

include hw

/-- A representative of the class of the origin is invariant up to coboundaries. -/
theorem scalarMap_sub_mem {g : ℂ} (hg : g ≠ 0) :
    singularCochainMap R R 2 (scalarMap g) w₀.1 - w₀.1 ∈
      relativeCoboundaries R ℂ R ({0}ᶜ : Set ℂ) 2 := by
  have h := map_mul_complexClass R hg
  rw [← hw, relativeCohomology.map_mk, relativeCohomology.mk_eq_mk_iff] at h
  exact h

/-- The properties hold in the open subsets of a chart domain. -/
theorem good_of_subset {V : Set B} {i : ℕ} (hV : V ⊆ A.U i) : A.Good w₀ V := by
  obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _ (sectionClass R ↥V)
  have hfib : ∀ (x : relativeCochains R W R D 2) (b : ↥V),
      singularCochainMap R R 2 (A.fibre i ⟨b.1, hV b.2⟩) x.1 =
        singularCochainMap R R 2 (fibreInclusion b) ((A.chartRestriction R hV).res 2 x).1 :=
    fun x b => by
      rw [A.chartRestriction_res hV, A.fibre_eq_comp hV b, singularCochainMap_comp,
        LinearMap.comp_apply]
  refine ⟨CochainSystem.IsExactAt.of_restriction (A.chartRestriction R hV)
      (CochainSystem.isExactAt_zero_of_isExactAt_cone _ (isExactAt_cone_section η hη 0)),
    CochainSystem.IsExactAt.of_restriction (A.chartRestriction R hV) (fun c hc => ?_),
    fun x hx hx0 => ?_, ?_⟩
  · obtain ⟨a, e, -, he⟩ :=
      CochainSystem.surjective_of_isExactAt_cone _ (isExactAt_cone_section η hη 1) hc
    exact ⟨e, by rw [← sub_zero c]; exact he⟩
  · let r := A.chartRestriction R hV
    have hcyc : singularCoboundary R (↥V × ℂ) R 2 (r.res 2 x).1 = 0 := by
      have h := (r.mem_iff 3 _).2 hx
      rw [show r.res 3 (pairD R D 2 x) = _ from r.res_d 2 x] at h
      exact mem_pairVanish_univ_iff.1 h
    let χ : relativeCocycles R (↥V × ℂ) R (offSection ↥V) 2 := ⟨_, (r.res 2 x).2, hcyc⟩
    have hχ : (Submodule.Quotient.mk χ : relativeCohomology R (↥V × ℂ) R (offSection ↥V) 2) = 0 :=
      eq_zero_of_forall_fibre _ fun b => by
        rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff]
        have h := hx0 i ⟨b.1, hV b.2⟩ b.2
        rw [sub_zero, hfib] at h
        exact h
    obtain ⟨y', hy', hyd⟩ := mem_relativeCoboundaries_succ_iff.1
      ((relativeCohomology.mk_eq_zero_iff χ).1 hχ)
    obtain ⟨y, hy⟩ := r.surjective 1 ⟨y', hy'⟩
    refine ⟨y, (r.mem_iff 2 _).1 (mem_pairVanish_univ_iff.2 ?_)⟩
    rw [map_sub, show r.res 2 (pairD R D 1 y) = _ from r.res_d 1 y, hy]
    exact sub_eq_zero.2 hyd.symm
  · obtain ⟨a, ha⟩ := (A.chartRestriction R hV).surjective 2 ⟨η.1, η.2.1⟩
    refine ⟨a, ((A.chartRestriction R hV).mem_iff 3 _).1 (mem_pairVanish_univ_iff.2 ?_),
      fibreEq_of_chart hV (fun g hg => scalarMap_sub_mem w₀ hw hg) fun b => ?_⟩
    · rw [show (A.chartRestriction R hV).res 3 (pairD R D 2 a) = _ from
        (A.chartRestriction R hV).res_d 2 a, ha]
      exact η.2.2
    · rw [hfib, ha]
      have h := map_fibreInclusion_sectionClass (R := R) b
      rw [← hη, ← hw, relativeCohomology.map_mk, relativeCohomology.mk_eq_mk_iff] at h
      exact h

/-- The properties hold over the whole base. -/
theorem good_univ : A.Good w₀ univ :=
  CochainSystem.property_univ (P := fun V => A.Good w₀ V)
    (fun _ _ hU hV h₁ h₂ h₃ => good_union w₀ hU hV h₁ h₂ h₃)
    (fun _ hm hV h => good_iUnion w₀ hm hV h) A.isOpen A.cover
    fun _ _ _ hsub => A.good_of_subset w₀ hw hsub

omit hw

/-- **The Thom class.**  There is exactly one class of `(W, D)` that restricts to the class of
the origin on every fibre. -/
theorem existsUnique_thomClass :
    ∃! u : relativeCohomology R W R D 2, ∀ (i : ℕ) (x : ↥(A.U i)),
      relativeCohomology.map R R 2 (A.fibre i x) (A.mapsTo_fibre i x) u = complexClass R := by
  obtain ⟨w₀, hw⟩ := Submodule.Quotient.mk_surjective _ (complexClass R)
  obtain ⟨-, -, huniq, a, ha, haw⟩ := A.good_univ w₀ hw
  let χ : relativeCocycles R W R D 2 := ⟨a.1, a.2, mem_pairVanish_univ_iff.1 ha⟩
  have hu : ∀ (i : ℕ) (x : ↥(A.U i)), relativeCohomology.map R R 2 (A.fibre i x)
      (A.mapsTo_fibre i x) (Submodule.Quotient.mk χ) = complexClass R := fun i x => by
    rw [← hw, relativeCohomology.map_mk, relativeCohomology.mk_eq_mk_iff]
    exact haw i x trivial
  refine ⟨Submodule.Quotient.mk χ, hu, fun u h => ?_⟩
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨y, hy⟩ := huniq (⟨ψ.1, ψ.2.1⟩ - a) (mem_pairVanish_univ_iff.2 (by
      change singularCoboundary R W R 2 (ψ.1 - a.1) = 0
      rw [map_sub, show singularCoboundary R W R 2 ψ.1 = 0 from ψ.2.2,
        show singularCoboundary R W R 2 a.1 = 0 from mem_pairVanish_univ_iff.1 ha, sub_zero]))
    (FibreEq.sub (fun i x _ => by
      have h' := h i x
      rw [← hw, relativeCohomology.map_mk, relativeCohomology.mk_eq_mk_iff] at h'
      exact h') haw)
  rw [relativeCohomology.mk_eq_mk_iff]
  exact mem_relativeCoboundaries_succ_iff.2
    ⟨y.1, y.2, (sub_eq_zero.1 (mem_pairVanish_univ_iff.1 hy)).symm⟩

variable (R) in
/-- The Thom class of the atlas. -/
noncomputable def thomClass : relativeCohomology R W R D 2 :=
  (A.existsUnique_thomClass (R := R)).choose

/-- The Thom class restricts to the class of the origin on each fibre. -/
theorem map_fibre_thomClass (i : ℕ) (x : ↥(A.U i)) :
    relativeCohomology.map R R 2 (A.fibre i x) (A.mapsTo_fibre i x) (A.thomClass R) =
      complexClass R :=
  (A.existsUnique_thomClass (R := R)).choose_spec.1 i x

/-- The Thom class is the only class with this property. -/
theorem eq_thomClass {u : relativeCohomology R W R D 2}
    (h : ∀ (i : ℕ) (x : ↥(A.U i)),
      relativeCohomology.map R R 2 (A.fibre i x) (A.mapsTo_fibre i x) u = complexClass R) :
    u = A.thomClass R :=
  (A.existsUnique_thomClass (R := R)).choose_spec.2 u h

/-- **The Thom isomorphism.**  The cone of the product with a representative of the Thom class
is exact over the whole base. -/
theorem isExactAt_cone_thomHom (η : relativeCocycles R W R D 2)
    (hη : (Submodule.Quotient.mk η : relativeCohomology R W R D 2) = A.thomClass R) (n : ℕ) :
    (CochainSystem.cone (thomHom q η)).IsExactAt univ n := by
  refine CochainSystem.isExactAt_univ A.isOpen A.cover (n := n) (fun i V _ hV m _ => ?_) n le_rfl
  refine isExactAt_thomHom_of_restrict q ?_
  let η' : relativeCocycles R (↥V × ℂ) R (offSection ↥V) 2 :=
    relativeCocycleMap R R 2 (A.chartOn hV : C(↥V × ℂ, ↥(q ⁻¹' V)))
      (fun p hp => by rw [A.preimage_chartOn hV] at hp; exact hp) (restrictCocycle q V η)
  refine isExactAt_thomHom_of_homeomorph (h := A.chartOn hV)
    (f' := (⟨Prod.fst, continuous_fst⟩ : C(↥V × ℂ, ↥V))) (η' := η')
    (fun p => (A.overMap_chartOn hV p).symm) (A.preimage_chartOn hV) rfl
    (isExactAt_cone_section η' (eq_of_forall_fibre _ _ fun b => ?_) m)
  rw [map_fibreInclusion_sectionClass, ← A.map_fibre_thomClass i ⟨b.1, hV b.2⟩, ← hη]
  rfl

end LineAtlas

end FurtherProofs.DInvariant.OpenCochains
