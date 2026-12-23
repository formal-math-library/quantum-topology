/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.HigherFusion.GappedBoundary.FramedCircle
import Canon.Lemmas.Bordism.Higher.SimplexTangent

/-!
# Families of planar bordisms

A smooth family of functions `h` of `(x, t₀)` over the extended simplex gives the hypersurfaces
`t₁ = h(x, t₀)`, framed by the components along `x`, `t₀` and `t₂`.  They form a simplex of the
framed bordisms if they are bounded and the cuts are transversal, and several such families with
disjoint hypersurfaces form a simplex of the tuples of disjoint framed bordisms.

## Main definitions

* `HigherFusion.PlanarFamily`: such families, with their cuts.
* `HigherFusion.PlanarFamily.toTuple`: the simplex of the tuples of framed bordisms.

## Main results

* `HigherFusion.PlanarFamily.toTuple_spatial`, `HigherFusion.PlanarFamily.toTuple_reindex`,
  `HigherFusion.PlanarFamily.toTuple_gamma`: the structure maps, and the union of some members.
-/

open CategoryTheory Bundle HigherBord Set
open scoped ContDiff Topology

noncomputable section

namespace HigherFusion

/-- **Families of planar bordisms**: functions `h β` of `(x, t₀)` over the extended simplex, with
cuts in the three directions of a box.  Where `t₁ = h β (x, t₀)` in the box, `x` is bounded and
`β` is determined; over the cuts in the direction `0` the function depends on `x`, and over those in
the direction `1` it is not stationary. -/
structure PlanarFamily (m : ℕ) (k : Fin 3 → ℕ) (l : ℕ) where
  /-- The cuts. -/
  I : ∀ i : Fin 3, IntSimplex (k i) l
  /-- The functions. -/
  h : Fin m → (Fin (l + 1) → ℝ) × ℝ × ℝ → ℝ
  contDiff : ∀ β, ContDiff ℝ ∞ (h β)
  bounded : ∃ R : ℝ, ∀ (β : Fin m) (s : ExtSimplex l) (x : ℝ) (t : Fin 3 → ℝ),
    (t, s) ∈ boxFamily I → h β (s.1, x, t 0) = t 1 → |x| ≤ R
  disjoint : ∀ (β β' : Fin m) (s : ExtSimplex l) (x : ℝ) (t : Fin 3 → ℝ), (t, s) ∈ boxFamily I →
    h β (s.1, x, t 0) = t 1 → h β' (s.1, x, t 0) = t 1 → β = β'
  cut_zero : ∀ β j (s : ExtSimplex l) (x : ℝ) (t : Fin 3 → ℝ), (t, s) ∈ boxFamily I →
    h β (s.1, x, t 0) = t 1 → t 0 ∈ Icc ((I 0).a j s) ((I 0).b j s) →
      fderiv ℝ (fun q => h β (s.1, q)) (x, t 0) (1, 0) ≠ 0
  cut_one : ∀ β j (s : ExtSimplex l) (x : ℝ) (t : Fin 3 → ℝ), (t, s) ∈ boxFamily I →
    h β (s.1, x, t 0) = t 1 → t 1 ∈ Icc ((I 1).a j s) ((I 1).b j s) →
      ∃ v, fderiv ℝ (fun q => h β (s.1, q)) (x, t 0) v ≠ 0

namespace PlanarFamily

variable {m : ℕ} {k : Fin 3 → ℕ} {l : ℕ} (P : PlanarFamily m k l) (β : Fin m)

theorem fderiv_slice (y : (Fin (l + 1) → ℝ) × ℝ × ℝ) (v : ℝ × ℝ) :
    fderiv ℝ (fun q => P.h β (y.1, q)) y.2 v = fderiv ℝ (P.h β) y (0, v) := by
  have h : HasFDerivAt (fun q => P.h β (y.1, q)) _ y.2 :=
    HasFDerivAt.comp (f := fun q => (y.1, q)) y.2
      (((P.contDiff β).differentiable (by simp)) y).hasFDerivAt (hasFDerivAt_prodMk_right y.1 y.2)
  rw [h.fderiv]
  rfl

/-- The hypersurfaces. -/
def graph : Set (HigherBord.Total 1 3 l) :=
  {x | P.h β (x.2.2.1, x.1 0, x.2.1 0) = x.2.1 1 ∧ x.2 ∈ boxFamily P.I}

/-- The equations of the hypersurfaces in the ambient vector space: that of the graph and that of
the extended simplex. -/
def equation (e : Ambient 1 3 l) : Fin 2 → ℝ :=
  ![P.h β (e.2.2, e.1 0, e.2.1 0) - e.2.1 1, ∑ i, e.2.2 i - 1]

theorem contDiff_equation : ContDiff ℝ ∞ (P.equation β) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact ((P.contDiff β).comp (by fun_prop)).sub (by fun_prop)
  · change ContDiff ℝ ∞ fun e : Ambient 1 3 l => ∑ i, e.2.2 i - 1
    fun_prop

theorem fderiv_equation (x e : Ambient 1 3 l) : fderiv ℝ (P.equation β) x e =
    ![fderiv ℝ (P.h β) (x.2.2, x.1 0, x.2.1 0) (e.2.2, e.1 0, e.2.1 0) - e.2.1 1,
      ∑ i, e.2.2 i] := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    ((P.contDiff_equation β).differentiable (by simp) x) fun i => ?_
  fin_cases i
  · have h1 : HasDerivAt
        (fun s : ℝ => P.h β ((x.2.2, x.1 0, x.2.1 0) + s • (e.2.2, e.1 0, e.2.1 0)))
        (fderiv ℝ (P.h β) (x.2.2, x.1 0, x.2.1 0) (e.2.2, e.1 0, e.2.1 0)) 0 :=
      (((P.contDiff β).differentiable (by simp)) _).hasFDerivAt.hasLineDerivAt _
    have h2 : HasDerivAt (fun s : ℝ => x.2.1 1 + s * e.2.1 1) (e.2.1 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.2.1 1)).const_add (x.2.1 1)
    exact h1.sub h2
  · have h1 : ∀ i, HasDerivAt (fun s : ℝ => x.2.2 i + s * e.2.2 i) (e.2.2 i) 0 := fun i => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.2.2 i)).const_add (x.2.2 i)
    exact (HasDerivAt.fun_sum fun i _ => h1 i).sub_const 1

variable {β} in
theorem isLocalEquation {x : HigherBord.Total 1 3 l} (hx : x ∈ P.graph β) :
    IsLocalEquation (HigherBord.Total.toAmbient '' P.graph β) x.toAmbient (P.equation β) := by
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box 1 P.I
  refine ⟨P.contDiff_equation β, fun y => ?_, W, hWo, (hW x).2 hx.2, ?_⟩
  · let w : Fin (l + 1) → ℝ := Pi.single 0 (y 1)
    refine ⟨(0, Pi.single (1 : Fin 3)
      (fderiv ℝ (P.h β) (x.2.2.1, x.1 0, x.2.1 0) (w, 0, 0) - y 0), w), ?_⟩
    rw [fderiv_equation]
    funext i
    fin_cases i
    · simp [HigherBord.Total.toAmbient]
    · simp [w]
  · ext e
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, h2⟩
      refine ⟨funext fun i => ?_, h2⟩
      fin_cases i
      · exact sub_eq_zero.2 hy.1
      · exact sub_eq_zero.2 y.2.2.2
    · rintro ⟨h1, h2⟩
      let z : HigherBord.Total 1 3 l := (e.1, e.2.1, ⟨e.2.2, sub_eq_zero.1 (congrFun h1 1)⟩)
      exact ⟨⟨z, ⟨sub_eq_zero.1 (congrFun h1 0), (hW z).1 h2⟩, rfl⟩, h2⟩

theorem isBounded_fst : Bornology.IsBounded (Prod.fst '' P.graph β) := by
  obtain ⟨R, hR⟩ := P.bounded
  refine (Metric.isBounded_closedBall (x := (0 : Fin 1 → ℝ)) (r := max R 0)).subset ?_
  rintro v ⟨x, hx, rfl⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
  intro i
  rw [Fin.fin_one_eq_zero i, Real.norm_eq_abs]
  exact (hR _ _ _ _ hx.2 hx.1).trans (le_max_left _ _)

variable {β} in
theorem mem_of_mem_closure {x : HigherBord.Total 1 3 l} (hx : x ∈ closure (P.graph β))
    (hbox : x.2 ∈ boxFamily P.I) : x ∈ P.graph β := by
  have hcl : IsClosed {y : HigherBord.Total 1 3 l | P.h β (y.2.2.1, y.1 0, y.2.1 0) = y.2.1 1} :=
    isClosed_eq ((P.contDiff β).continuous.comp (by unfold HigherBord.Total; fun_prop))
      (by unfold HigherBord.Total; fun_prop)
  exact ⟨closure_minimal (fun y hy => hy.1) hcl hx, hbox⟩

/-- The bordisms without framing. -/
def toPBordSimplex : PBordSimplex 1 3 3 k l where
  I := P.I
  M := P.graph β
  subset_box _ hx := hx.2
  isBounded := P.isBounded_fst β
  isClosed _ hx hbox := P.mem_of_mem_closure hx hbox
  proper _ hK hKc := isCompact_inter_preimage_of_isBounded (P.isBounded_fst β)
    (fun _ hx hbox => P.mem_of_mem_closure hx hbox) hK hKc
  submersion x hx := by
    refine ⟨⟨x, hx, rfl⟩, 2, P.equation β, ?_, P.isLocalEquation hx,
      fun e he => (P.isLocalEquation hx).simplexProj_mem hx he, fun w hw =>
        ⟨(0, Pi.single (1 : Fin 3) (fderiv ℝ (P.h β) (x.2.2.1, x.1 0, x.2.1 0) (w, 0, 0)), w),
          ?_, rfl⟩⟩
    · rw [finrank_ambient]
      ring
    · rw [fderiv_equation]
      funext i
      fin_cases i
      · simp [HigherBord.Total.toAmbient]
      · exact (mem_simplexDirection w).1 hw
  cut_submersive i j x hx h1 h2 := by
    refine ⟨⟨x, hx, rfl⟩, 2, P.equation β, ?_, P.isLocalEquation hx,
      fun e he => (P.isLocalEquation hx).cutProj_mem hx i he, fun w hw => ?_⟩
    · rw [finrank_ambient]
      ring
    · set D := fderiv ℝ (P.h β) (x.2.2.1, x.1 0, x.2.1 0) with hD
      let W : Fin 3 → ℝ := fun m => if hm : i ≤ m then w.1 ⟨m, hm⟩ else 0
      have hkey : ∃ (a : ℝ) (T : Fin 3 → ℝ), D (w.2, a, T 0) = T 1 ∧ ∀ m, i ≤ m → T m = W m := by
        obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by
          fin_cases i <;> simp
        · have h10 : D (0, 1, 0) ≠ 0 := by
            have h := P.cut_zero β j _ _ _ hx.2 hx.1 ⟨h1, h2⟩
            rwa [P.fderiv_slice β (x.2.2.1, x.1 0, x.2.1 0)] at h
          refine ⟨(W 1 - D (w.2, 0, W 0)) / D (0, 1, 0), W, ?_, fun m _ => rfl⟩
          have hs : (w.2, (W 1 - D (w.2, 0, W 0)) / D (0, 1, 0), W 0) =
              ((W 1 - D (w.2, 0, W 0)) / D (0, 1, 0)) • (0, 1, 0) + (w.2, 0, W 0) := by simp
          rw [hs, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ h10]
          ring
        · obtain ⟨v, hv⟩ := P.cut_one β j _ _ _ hx.2 hx.1 ⟨h1, h2⟩
          have hv' : D (0, v) ≠ 0 := by
            rwa [P.fderiv_slice β (x.2.2.1, x.1 0, x.2.1 0)] at hv
          set c := (W 1 - D (w.2, 0, 0)) / D (0, v) with hc
          refine ⟨c * v.1, ![c * v.2, W 1, W 2], ?_, fun m hm => ?_⟩
          · have hs : ((w.2, c * v.1, c * v.2) : (Fin (l + 1) → ℝ) × ℝ × ℝ) =
                c • (0, v) + (w.2, 0, 0) := by
              simp [Prod.ext_iff]
            change D (w.2, c * v.1, c * v.2) = W 1
            rw [hs, map_add, map_smul, smul_eq_mul, hc, div_mul_cancel₀ _ hv']
            ring
          · fin_cases m
            · exact absurd hm (by decide)
            · rfl
            · rfl
        · refine ⟨0, ![0, D (w.2, 0, 0), W 2], rfl, fun m hm => ?_⟩
          fin_cases m
          · exact absurd hm (by decide)
          · exact absurd hm (by decide)
          · rfl
      obtain ⟨a, T, hT, hT'⟩ := hkey
      refine ⟨(fun _ => a, T, w.2), ?_, Prod.ext (funext fun m => ?_) rfl⟩
      · rw [fderiv_equation]
        funext b
        fin_cases b
        · exact sub_eq_zero.2 hT
        · exact (mem_simplexDirection w.2).1 hw.2
      · exact (hT' m.1 m.2).trans (dif_pos m.2)

variable {β} in
/-- A vector is tangent to a hypersurface of the family exactly when its component along `t₁` is
the derivative of `h` at its components along `(x, t₀)`. -/
theorem mem_verticalSpace {x : HigherBord.Total 1 3 l} (hx : x ∈ P.graph β)
    (u : (Fin 1 → ℝ) × (Fin 3 → ℝ)) : u ∈ verticalSpace (P.graph β) x ↔
      fderiv ℝ (P.h β) (x.2.2.1, x.1 0, x.2.1 0) (0, u.1 0, u.2 0) = u.2 1 := by
  change (u.1, u.2, (0 : Fin (l + 1) → ℝ)) ∈
    tangentSpace (HigherBord.Total.toAmbient '' P.graph β) x.toAmbient ↔ _
  rw [tangentSpace_eq_ker (P.isLocalEquation hx) ⟨x, hx, rfl⟩, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, fderiv_equation]
  refine ⟨fun hu => sub_eq_zero.1 (congrFun hu 0), fun hu => funext fun i => ?_⟩
  fin_cases i
  · exact sub_eq_zero.2 hu
  · simp

/-- The components along `x`, `t₀` and `t₂` of a tangent vector determine it, and are arbitrary. -/
def triv (x : P.graph β) : verticalSpace (P.graph β) x.1 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun u := boundingForm u.1
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _
  invFun v := ⟨(fun _ => v 0, ![v 1,
    fderiv ℝ (P.h β) (x.1.2.2.1, x.1.1 0, x.1.2.1 0) (0, v 0, v 1), v 2]),
      (P.mem_verticalSpace x.2 _).2 rfl⟩
  left_inv u := by
    refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · rw [Fin.fin_one_eq_zero i]
      rfl
    · fin_cases i
      · rfl
      · exact (P.mem_verticalSpace x.2 _).1 u.2
      · rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl

/-- The framed bordisms of the family: the framing of the plane. -/
def toStrSimplex : StrSimplex (EuclideanSpace ℝ (Fin 3))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 1 3 3 k l :=
  StrSimplex.ofContinuous (P.toPBordSimplex β) (fun _ => PUnit.unit) continuous_const (P.triv β)
    ((Bundle.Trivial.isInducing_toProd PUnit.{1} (EuclideanSpace ℝ (Fin 3))).continuous_iff.2
      (continuous_const.prodMk
        (continuous_boundingForm.comp (continuous_snd.comp continuous_subtype_val))))

variable {β} in
/-- The triples of the graph of a family of planar bordisms. -/
theorem mem_graphInf {z : GraphInf (EuclideanSpace ℝ (Fin 3))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 l} :
    z ∈ (P.toStrSimplex β).graphInf ↔
      ∃ (x : HigherBord.Total 1 3 l) (u : (Fin 1 → ℝ) × (Fin 3 → ℝ)),
        (x ∈ P.graph β ∧ u ∈ verticalSpace (P.graph β) x) ∧
          ((x.toInf, (extendZero 1 u.1, u.2)), ⟨PUnit.unit, boundingForm u⟩) = z :=
  ⟨fun ⟨q, hq⟩ => ⟨q.1.1, q.1.2, q.2, hq⟩, fun ⟨x, u, hq, hz⟩ => ⟨⟨(x, u), hq⟩, hz⟩⟩

/-- The simplex of the tuples of disjoint framed bordisms. -/
def toTuple : StableStrTuple (EuclideanSpace ℝ (Fin 3))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 3 m k l :=
  ⟨(P.I, fun β => (P.toStrSimplex β).graphInf), ⟨1, fun β => ⟨P.toStrSimplex β, rfl, rfl⟩⟩,
    fun β β' hβ => by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨_, hz, rfl⟩ ⟨_, hz', h⟩
      obtain ⟨x, u, hx, rfl⟩ := P.mem_graphInf.1 hz
      obtain ⟨x', u', hx', rfl⟩ := P.mem_graphInf.1 hz'
      obtain rfl : x' = x := HigherBord.Total.toInf_injective h
      exact hβ (P.disjoint β β' _ _ _ hx.1.2 hx.1.1 hx'.1.1)⟩

variable {P} in
/-- Families with the same cuts and hypersurfaces have the same framed bordisms. -/
theorem toTuple_eq {Q : PlanarFamily m k l} (hI : P.I = Q.I) (h : ∀ β, P.graph β = Q.graph β) :
    P.toTuple = Q.toTuple := by
  refine Subtype.ext (Prod.ext hI (funext fun β => Set.ext fun z => ?_))
  refine P.mem_graphInf.trans (Iff.trans ?_ Q.mem_graphInf.symm)
  rw [h]

/-- Families of planar bordisms pull back along maps of vertex sets. -/
def spatial {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1)) : PlanarFamily m k l' where
  I i := (P.I i).spatial f
  h β y := P.h β (ExtSimplex.pushforward f y.1, y.2)
  contDiff β := (P.contDiff β).comp (by fun_prop)
  bounded := P.bounded.imp fun _ hR β s x t ht => hR β (ExtSimplex.map f s) x t ht
  disjoint β β' s x t ht := P.disjoint β β' (ExtSimplex.map f s) x t ht
  cut_zero β j s x t ht := P.cut_zero β j (ExtSimplex.map f s) x t ht
  cut_one β j s x t ht := P.cut_one β j (ExtSimplex.map f s) x t ht

/-- The framed bordisms of a pulled back family are pulled back. -/
theorem toTuple_spatial {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1)) :
    P.toTuple.spatial f = (P.spatial f).toTuple := by
  refine Subtype.ext (Prod.ext rfl (funext fun β => ?_))
  refine ((P.toStrSimplex β).graphInf_spatial f).symm.trans (congrArg StrSimplex.graphInf ?_)
  exact StrSimplex.ext_total rfl fun _ _ _ => rfl

/-- Families of planar bordisms cut at selected intervals. -/
def reindex {k' : Fin 3 → ℕ} (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) :
    PlanarFamily m k' l where
  I i := (P.I i).reindex (g i)
  h := P.h
  contDiff := P.contDiff
  bounded := P.bounded.imp fun _ hR β s x t ht => hR β s x t (boxFamily_reindex_subset P.I g ht)
  disjoint β β' s x t ht := P.disjoint β β' s x t (boxFamily_reindex_subset P.I g ht)
  cut_zero β j s x t ht := P.cut_zero β (g 0 j) s x t (boxFamily_reindex_subset P.I g ht)
  cut_one β j s x t ht := P.cut_one β (g 1 j) s x t (boxFamily_reindex_subset P.I g ht)

/-- The framed bordisms of a family cut at selected intervals are those cut there. -/
theorem toTuple_reindex {k' : Fin 3 → ℕ} (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) :
    P.toTuple.reindex g = (P.reindex g).toTuple := by
  refine Subtype.ext (Prod.ext rfl (funext fun β => ?_))
  refine ((P.toStrSimplex β).graphInf_reindex g).symm.trans (congrArg StrSimplex.graphInf ?_)
  refine StrSimplex.ext_total (PBordSimplex.ext rfl (Set.ext fun x => ?_)) fun _ _ _ => rfl
  exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, boxFamily_reindex_subset P.I g hx.2⟩, hx.2⟩⟩

/-- The union of some members of a family, for a map `f` of pointed sets: the family `Q` has as
hypersurfaces the unions of those of `P` over the fibres of `f`. -/
theorem toTuple_gamma {m' : ℕ} (f : Fin (m + 1) → Fin (m' + 1)) (Q : PlanarFamily m' k l)
    (hI : P.I = Q.I)
    (h : ∀ j, Q.graph j = ⋃ β : Fin m, ⋃ (_ : f β.succ = j.succ), P.graph β) :
    P.toTuple.gamma f = Q.toTuple := by
  refine Subtype.ext (Prod.ext hI (funext fun j => Set.ext fun z => ?_))
  have hv : ∀ β, f β.succ = j.succ → ∀ x ∈ P.graph β,
      verticalSpace (Q.graph j) x = verticalSpace (P.graph β) x := fun β hβ x hx => by
    have hu := PBordSimplex.verticalSpace_iUnion P.I
      (fun γ : {γ : Fin m // f γ.succ = j.succ} => P.toPBordSimplex γ.1) (fun _ => rfl)
      (fun γ γ' hγ => Set.disjoint_left.2 fun y hy hy' =>
        hγ (Subtype.ext (P.disjoint _ _ _ _ _ hy.2 hy.1 hy'.1))) ⟨β, hβ⟩ x hx
    rw [iUnion_subtype] at hu
    exact (congrArg (verticalSpace · x) (h j)).trans hu
  refine Iff.trans ?_ Q.mem_graphInf.symm
  simp only [StableStrTuple.gamma, toTuple, mem_iUnion, mem_graphInf]
  constructor
  · rintro ⟨β, hβ, x, u, hx, rfl⟩
    exact ⟨x, u, ⟨(h j).symm ▸ mem_iUnion₂.2 ⟨β, hβ, hx.1⟩, (hv β hβ x hx.1).symm ▸ hx.2⟩, rfl⟩
  · rintro ⟨x, u, hx, rfl⟩
    obtain ⟨β, hβ, hx'⟩ := mem_iUnion₂.1 (h j ▸ hx.1)
    exact ⟨β, hβ, x, u, ⟨hx', hv β hβ x hx' ▸ hx.2⟩, rfl⟩

/-- A planar bordism, as a family over the point. -/
def ofGraph {I : ∀ i : Fin 3, IntSimplex (k i) 0} {h : ℝ × ℝ → ℝ} (hp : IsGraphBordism I h) :
    PlanarFamily 1 k 0 where
  I := I
  h _ y := h y.2
  contDiff _ := hp.contDiff.comp contDiff_snd
  bounded := hp.bounded.imp fun _ hR _ s x t ht hx => hR (fun _ => x, t, s) ⟨hx, ht⟩
  disjoint _ _ _ _ _ _ _ _ := Subsingleton.elim _ _
  cut_zero _ j s x t ht hx hj := hp.cut_zero j (fun _ => x, t, s) ⟨hx, ht⟩ hj.1 hj.2
  cut_one _ j s x t ht hx hj := hp.cut_one j (fun _ => x, t, s) ⟨hx, ht⟩ hj.1 hj.2

/-- The framed bordism of a planar bordism with the framing of the plane. -/
theorem toStrSimplex_ofGraph {I : ∀ i : Fin 3, IntSimplex (k i) 0} {h : ℝ × ℝ → ℝ}
    (hp : IsGraphBordism I h) (hL) (hc) :
    planarStrSimplex I h hp (fun _ => boundingForm) hL hc = (ofGraph hp).toStrSimplex 0 :=
  StrSimplex.ext_total rfl fun _ _ _ => rfl

/-- The bounding circle is a planar bordism. -/
theorem toTuple_circle : (ofGraph isGraphBordism_circle).toTuple = boundingCircle :=
  Subtype.ext (Prod.ext rfl (funext fun β => by
    obtain rfl := Fin.fin_one_eq_zero β
    exact congrArg StrSimplex.graphInf (toStrSimplex_ofGraph isGraphBordism_circle _ _).symm))

/-- The disc that fills the bounding circle is a planar bordism. -/
theorem toTuple_disc : (ofGraph isGraphBordism_disc).toTuple = boundingDisc :=
  Subtype.ext (Prod.ext rfl (funext fun β => by
    obtain rfl := Fin.fin_one_eq_zero β
    exact congrArg StrSimplex.graphInf (toStrSimplex_ofGraph isGraphBordism_disc _ _).symm))

end PlanarFamily

end HigherFusion

end
