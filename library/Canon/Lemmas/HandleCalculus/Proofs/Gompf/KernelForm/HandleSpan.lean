/-
Closed curves that generate the first homology of the surface over a triangle.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.HandleCircles
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.OpenPart
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.TrivialHomology
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.Triangulation.Realization
import Canon.Models.FirstHomology

/-!
# The curves of the handles generate the first homology

A surface of genus `g` with one boundary circle over a triangle has `g` disjoint handles.  The two
curves of each of them have dual maps to the circle, since the handle gives coordinates near the
curves.  So these `2 g` curves generate the first homology of the surface, and also that of its part
over the open core of a tube about the triangle.

## Main results

* `HandleCalculus.Gompf.span_clsMap_eq_top`: closed curves with dual maps to the circle generate the
  first homology.
* `HandleCalculus.Gompf.exists_extend_circle`: a map to the circle given near a compact set extends.
* `HandleCalculus.Gompf.exists_iSup_range_pushHomology_eq_top`: the curves of the handles generate
  the first homology of the open surface.
-/

open Set Function Topology Filter AlgebraicTopology CategoryTheory Canon Canon.EdgeTwist
open FirstHomology FirstHomology.Singular
open HandleCalculus.Wall (ClosedFour)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

/-- A family that has a dual family of forms generates a module with as many generators. -/
theorem span_eq_top_of_dual {R H ι κ : Type*} [CommRing R] [AddCommGroup H] [Module R H] [Fintype ι]
    [DecidableEq ι] [Fintype κ] (hκ : Fintype.card κ = Fintype.card ι) {a : κ → H}
    (ha : Submodule.span R (range a) = ⊤) {c : ι → H} {u : ι → H →ₗ[R] R}
    (h : ∀ i j, u i (c j) = if i = j then 1 else 0) : Submodule.span R (range c) = ⊤ := by
  let e := Fintype.equivOfCardEq hκ
  let A : (ι → R) →ₗ[R] H := Fintype.linearCombination R (a ∘ e.symm)
  let U : H →ₗ[R] ι → R := LinearMap.pi u
  have hA : Function.Surjective A := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, e.symm.surjective.range_comp, ha]
  have hU : ∀ r, U (Fintype.linearCombination R c r) = r := fun r => funext fun i => by
    simp [U, Fintype.linearCombination_apply, h]
  have hUA : Function.Injective (U ∘ₗ A) := OrzechProperty.injective_of_surjective_endomorphism _
    ((show Function.Surjective U from fun r => ⟨_, hU r⟩).comp hA)
  have hUi : Function.Injective U := fun x y hxy => by
    obtain ⟨x, rfl⟩ := hA x
    obtain ⟨y, rfl⟩ := hA y
    exact congrArg A (hUA hxy)
  refine (Submodule.eq_top_iff').2 fun x => ?_
  rw [← hUi (hU (U x)), ← Fintype.range_linearCombination]
  exact ⟨_, rfl⟩

variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]

/-- The class of an element of the fundamental group in the first homology. -/
def loopClass (x : X) : FundamentalGroup X x →* Multiplicative (H1 R X) where
  toFun γ := .ofAdd (Quotient.lift (fun p : Path x x => cls R p) (fun _ _ h => cls_homotopic R h) γ)
  map_one' := congrArg Multiplicative.ofAdd (cls_refl R x)
  map_mul' γ δ := by
    induction γ using Path.Homotopic.Quotient.ind with | mk γ => ?_
    induction δ using Path.Homotopic.Quotient.ind with | mk δ => ?_
    exact congrArg Multiplicative.ofAdd ((cls_trans R δ γ).trans (add_comm _ _))

/-- Generators of the abelianised fundamental group of a path connected space give generators of its
first homology. -/
theorem span_range_loopClass_eq_top [PathConnectedSpace X] {x : X} {κ : Type*}
    {a : κ → Abelianization (FundamentalGroup X x)} (ha : Subgroup.closure (range a) = ⊤) :
    Submodule.span R (range fun k => (Abelianization.lift (loopClass R x) (a k)).toAdd) = ⊤ := by
  set S := Submodule.span R (range fun k => (Abelianization.lift (loopClass R x) (a k)).toAdd)
  have hS : ∀ g, (Abelianization.lift (loopClass R x) g).toAdd ∈ S := fun g => by
    have hg : g ∈ Subgroup.closure (range a) := ha ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem g hg => exact Submodule.subset_span (by obtain ⟨k, rfl⟩ := hg; exact ⟨k, rfl⟩)
    | one => rw [map_one]; exact zero_mem _
    | mul g h _ _ hg hh => rw [map_mul]; exact add_mem hg hh
    | inv g _ hg => rw [map_inv]; exact neg_mem hg
  rw [eq_top_iff, ← cls_span R, Submodule.span_le]
  rintro _ ⟨⟨b, γ⟩, rfl⟩
  let p : Path x b := PathConnectedSpace.somePath x b
  have h1 : cls R γ = cls R (p.trans (γ.trans p.symm)) := toOpc_injective (by
    simp only [toOpc_cls, opc_trans, opc_symm]
    abel)
  change cls R γ ∈ S
  rw [h1]
  exact hS (Abelianization.of (FundamentalGroup.fromPath ⟦p.trans (γ.trans p.symm)⟧))

/-- **Closed curves that generate the first homology.**  On a compact surface of genus `g` with one
boundary circle, `2 g` closed curves with dual maps to the circle generate the first homology. -/
theorem span_clsMap_eq_top {g : ℕ} (hX : Surface.IsOfType X g 1 0)
    {c : Fin g ⊕ Fin g → C(Circle, X)} {u : Fin g ⊕ Fin g → C(X, Circle)}
    (h1 : ∀ i, (u i).comp (c i) = ContinuousMap.id Circle)
    (h0 : ∀ i j, i ≠ j → ((u i).comp (c j)).Nullhomotopic) :
    Submodule.span R (range fun i => clsMap R (c i)) = ⊤ := by
  have := hX.pathConnectedSpace
  obtain ⟨x⟩ := hX.nonempty
  obtain ⟨a, ha⟩ := hX.exists_closure_range_eq_top x
  refine span_eq_top_of_dual (by simp; omega) (span_range_loopClass_eq_top R ha)
    (u := fun i => (circleEquiv R).toLinearMap ∘ₗ H1map R (u i)) fun i j => ?_
  rw [LinearMap.comp_apply, H1map_clsMap]
  split_ifs with h
  · subst h
    rw [h1]
    exact (congrArg _ (LinearMap.congr_fun (H1map_id R) _)).trans (circleEquiv_circPath R)
  · obtain ⟨y, hy⟩ := h0 i j h
    rw [clsMap, H1map_eq_of_homotopic R hy, H1map_const, LinearMap.zero_apply, map_zero]

/-- The points of the circle other than `1` have a continuous angle. -/
theorem exists_continuousOn_angle : ∃ L : Circle → ℝ, ContinuousOn L {1}ᶜ ∧
    ∀ z, Circle.exp (L z) = z := by
  refine ⟨fun z => Complex.arg (-z : ℂ) + Real.pi, fun z hz => ContinuousAt.continuousWithinAt
    (ContinuousAt.add ?_ continuousAt_const), fun z => Circle.ext ?_⟩
  · refine (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 ?_)).comp
      (f := fun z : Circle => (-z : ℂ)) (by fun_prop)
    by_contra! h
    refine hz (Circle.ext ?_)
    have h1 : (z : ℂ).im = 0 := by simpa using h.2
    have h2 : 0 ≤ (z : ℂ).re := by simpa using h.1
    have h3 : (z : ℂ).re ^ 2 = 1 := by
      have := Circle.normSq_coe z
      rw [Complex.normSq_apply, h1] at this
      linarith
    exact Complex.ext (by simpa using (pow_eq_one_iff_of_nonneg h2 two_ne_zero).1 h3) h1
  · have h1 := Complex.norm_mul_exp_arg_mul_I (-z : ℂ)
    rw [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul] at h1
    rw [Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, h1]
    ring

/-- **Extension of a map to the circle.**  Let `e` be a local homeomorphism, one to one, at the
points of a compact subset `s` of a compact space with a map `p` to the circle which takes the value
`1` only on `s`.  Then `p` on `s` extends to the target of `e`, with an angle on a closed set away
from the image of `s`. -/
theorem exists_extend_circle {T F : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    [TopologicalSpace F] [NormalSpace F] [T2Space F] {e : T → F} {s : Set T} (hs : IsCompact s)
    (he : IsLocalHomeomorphOn e s) (hi : InjOn e s) {K : Set F} (hK : IsClosed K)
    (hKs : Disjoint K (e '' s)) (p : C(T, Circle)) (hp : ∀ t, p t = 1 → t ∈ s) :
    ∃ (u : C(F, Circle)) (φ : C(F, ℝ)), (∀ t ∈ s, u (e t) = p t) ∧
      ∀ x ∈ K, u x = Circle.exp (φ x) := by
  obtain ⟨L, hL, hLe⟩ := exists_continuousOn_angle
  -- a neighbourhood of `s` on which `e` is one to one and open
  obtain ⟨U, hU, hUi⟩ := hi.exists_mem_nhdsSet hs (fun x hx => he.continuousAt hx) fun x hx => by
    obtain ⟨Φ, hΦ, rfl⟩ := he x hx
    exact ⟨_, Φ.open_source.mem_nhds hΦ, Φ.injOn⟩
  have hU' : {t | t ∈ U ∧ map e (𝓝 t) = 𝓝 (e t) ∧ e t ∉ K} ∈ 𝓝ˢ s := by
    refine inter_mem hU (mem_nhdsSet_iff_forall.2 fun x hx => ?_)
    have h1 : ∀ᶠ t in 𝓝 x, map e (𝓝 t) = 𝓝 (e t) := by
      obtain ⟨Φ, hΦ, rfl⟩ := he x hx
      filter_upwards [Φ.open_source.mem_nhds hΦ] with t ht using Φ.map_nhds_eq ht
    exact h1.and ((he.continuousAt hx).eventually_mem (hK.isOpen_compl.mem_nhds fun h =>
      disjoint_left.1 hKs h ⟨x, hx, rfl⟩))
  obtain ⟨O, hO, hsO, hOU⟩ := mem_nhdsSet_iff_exists.1 hU'
  obtain ⟨V, hV, hsV, hVO⟩ := normal_exists_closure_subset hs.isClosed hO hsO
  have hcl : ContinuousOn e (closure V) := fun t ht =>
    (show ContinuousAt e t from (hOU (hVO ht)).2.1.le).continuousWithinAt
  -- the map on the closure of the neighbourhood
  have hE : IsClosedEmbedding ((closure V).domRestrict e) := by
    have : CompactSpace (closure V) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
    exact hcl.domRestrict.isClosedEmbedding fun a b h =>
      Subtype.ext (hUi (hOU (hVO a.2)).1 (hOU (hVO b.2)).1 h)
  have hB : IsClosedEmbedding ((closure V \ V).domRestrict e) := by
    have : CompactSpace ↥(closure V \ V) :=
      isCompact_iff_compactSpace.1 (isClosed_closure.sdiff hV).isCompact
    exact (hcl.mono sdiff_subset).domRestrict.isClosedEmbedding fun a b h =>
      Subtype.ext (hUi (hOU (hVO a.2.1)).1 (hOU (hVO b.2.1)).1 h)
  obtain ⟨φ, hφ⟩ := ContinuousMap.exists_extension hB (⟨(closure V \ V).domRestrict (L ∘ p),
    (hL.comp p.continuous.continuousOn fun t ht h => ht.2 (hsV (hp t h))).domRestrict⟩ : C(_, ℝ))
  have hφ' : ∀ t ∈ closure V \ V, Circle.exp (φ (e t)) = p t := fun t ht =>
    (congrArg Circle.exp (DFunLike.congr_fun hφ ⟨t, ht⟩)).trans (hLe _)
  have hV' : IsOpen (e '' V) := isOpen_iff_mem_nhds.2 fun _ ⟨t, ht, h⟩ => h ▸
    (hOU (hVO (subset_closure ht))).2.1 ▸ image_mem_map (hV.mem_nhds ht)
  -- the map near the image of `s` and away from it
  classical
  let E := hE.isEmbedding.toHomeomorph
  let u : F → Circle := fun x => if h : x ∈ range ((closure V).domRestrict e) then
    p (E.symm ⟨x, h⟩).1 else Circle.exp (φ x)
  have hu : ∀ t ∈ closure V, u (e t) = p t := fun t ht => by
    have h1 : E.symm ⟨e t, ⟨t, ht⟩, rfl⟩ = ⟨t, ht⟩ := E.symm_apply_eq.2 rfl
    rw [show u (e t) = p (E.symm ⟨e t, ⟨t, ht⟩, rfl⟩).1 from dif_pos _, h1]
  have hu' : ∀ x ∉ e '' V, u x = Circle.exp (φ x) := fun x hx => by
    by_cases h : x ∈ range ((closure V).domRestrict e)
    · obtain ⟨⟨t, ht⟩, rfl⟩ := h
      exact (hu t ht).trans (hφ' t ⟨ht, fun h => hx ⟨t, h, rfl⟩⟩).symm
    · exact dif_neg h
  have hc : Continuous u := by
    rw [← continuousOn_univ, ← union_compl_self (e '' V)]
    refine ContinuousOn.mono (s := range ((closure V).domRestrict e) ∪ (e '' V)ᶜ) ?_
      (union_subset_union_left _ fun _ ⟨t, ht, h⟩ => ⟨⟨t, subset_closure ht⟩, h⟩)
    refine ContinuousOn.union_of_isClosed ?_ ?_ hE.isClosed_range hV'.isClosed_compl
    · refine continuousOn_iff_continuous_domRestrict.2 ((p.continuous.comp
        (continuous_subtype_val.comp E.symm.continuous)).congr fun x =>
          (show u x = p (E.symm x).1 from dif_pos x.2).symm)
    · exact (Circle.exp.continuous.comp φ.continuous).continuousOn.congr hu'
  refine ⟨⟨u, hc⟩, φ, fun t ht => hu t (subset_closure (hsV ht)), fun x hx => hu' x ?_⟩
  rintro ⟨t, ht, rfl⟩
  exact (hOU (hVO (subset_closure ht))).2.2 hx

/-- The first homology of the trivial system as that made of loops. -/
def firstHomologyEquiv (X : Type) [TopologicalSpace X] :
    (EdgeTwist.trivial X R).Homology univ 1 ≃ₗ[R] H1 R X :=
  (trivialHomologyEquiv X R 1).trans (((singularHomologyFunctor (ModuleCat.{0} R) 1).mapIso
    (ULift.moduleEquiv (R := R) (M := R)).toModuleIso).app (TopCat.of X)).toLinearEquiv

/-- The isomorphism is natural. -/
theorem firstHomologyEquiv_pushHomology {Y : Type} [TopologicalSpace Y] (f : C(X, Y))
    (x : (EdgeTwist.trivial X R).Homology univ 1) :
    firstHomologyEquiv R Y ((EdgeTwist.trivial Y R).pushHomology f 1 x) =
      H1map R f (firstHomologyEquiv R X x) := by
  refine (congrArg _ (trivialHomologyEquiv_pushHomology f x)).trans ?_
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (((singularHomologyFunctor (ModuleCat.{0} R) 1).map
      (ULift.moduleEquiv (R := R) (M := R)).toModuleIso.hom).naturality (TopCat.ofHom f))) _

/-- **Closed curves that generate the first homology**, with coefficients in the trivial system. -/
theorem iSup_range_pushHomology_eq_top {g : ℕ} (hX : Surface.IsOfType X g 1 0)
    {c : Fin g ⊕ Fin g → C(Circle, X)} {u : Fin g ⊕ Fin g → C(X, Circle)}
    (h1 : ∀ i, (u i).comp (c i) = ContinuousMap.id Circle)
    (h0 : ∀ i j, i ≠ j → ((u i).comp (c j)).Nullhomotopic) :
    ⨆ i, LinearMap.range ((EdgeTwist.trivial X R).pushHomology (c i) 1) = ⊤ := by
  set S := ⨆ i, LinearMap.range ((EdgeTwist.trivial X R).pushHomology (c i) 1)
  have h : Submodule.span R (range fun i => clsMap R (c i)) ≤
      S.map (firstHomologyEquiv R X).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨(EdgeTwist.trivial X R).pushHomology (c i) 1 ((firstHomologyEquiv R Circle).symm
      (cls R circPath)), Submodule.mem_iSup_of_mem i ⟨_, rfl⟩, ?_⟩
    refine (firstHomologyEquiv_pushHomology R (c i) _).trans ?_
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [span_clsMap_eq_top R hX h1 h0, top_le_iff] at h
  refine (Submodule.eq_top_iff').2 fun x => ?_
  obtain ⟨y, hy, hyx⟩ := h.ge (Submodule.mem_top (x := firstHomologyEquiv R X x))
  exact (firstHomologyEquiv R X).injective hyx ▸ hy

/-- **The curves of disjoint handles generate the first homology** of a surface with as many handles
as its genus. -/
theorem iSup_range_pushHomology_handles_eq_top {g : ℕ} (hX : Surface.IsOfType X g 1 0)
    {e : Fin g → Circle × Circle → X} (he : ∀ i, IsLocalHomeomorphOn (e i) wedge)
    (hi : ∀ i, InjOn (e i) wedge) (hd : Pairwise fun i j => Disjoint (e i '' wedge) (e j '' wedge))
    {c : Fin g ⊕ Fin g → C(Circle, X)} (h1 : ∀ i z, c (.inl i) z = e i (z, 1))
    (h2 : ∀ i z, c (.inr i) z = e i (1, z)) :
    ⨆ i, LinearMap.range ((EdgeTwist.trivial X R).pushHomology (c i) 1) = ⊤ := by
  have := hX.compactSpace
  have := hX.t2Space
  let o : Fin g ⊕ Fin g → Fin g := Sum.elim id id
  let p : Fin g ⊕ Fin g → C(Circle × Circle, Circle) := Sum.elim (fun _ => .fst) fun _ => .snd
  have hK : ∀ i, IsClosed (⋃ j ∈ ({i}ᶜ : Set (Fin g)), e j '' wedge) := fun i =>
    (toFinite _).isClosed_biUnion fun j _ => (isCompact_wedge.image_of_continuousOn fun x hx =>
      ((he j).continuousAt hx).continuousWithinAt).isClosed
  choose u φ hu hφ using fun i => exists_extend_circle isCompact_wedge (he (o i)) (hi (o i))
    (hK (o i)) (disjoint_iUnion₂_left.2 fun j hj => hd hj) (p i)
    (by rintro ⟨a, b⟩ h; obtain i | i := i; exacts [Or.inl h, Or.inr h])
  refine iSup_range_pushHomology_eq_top R hX (u := u) (fun i => ContinuousMap.ext fun z => ?_)
    fun i j hij => ?_
  · obtain i | i := i
    · exact (congrArg _ (h1 i z)).trans (hu (.inl i) (z, 1) (Or.inr rfl))
    · exact (congrArg _ (h2 i z)).trans (hu (.inr i) (1, z) (Or.inl rfl))
  · by_cases ho : o j = o i
    · suffices h : (u i).comp (c j) = .const _ 1 from ⟨1, h ▸ .refl _⟩
      refine ContinuousMap.ext fun z => ?_
      obtain i | i := i <;> obtain j | j := j <;> obtain rfl : j = i := ho
      · exact absurd rfl hij
      · exact (congrArg _ (h2 j z)).trans (hu (.inl j) (1, z) (Or.inl rfl))
      · exact (congrArg _ (h1 j z)).trans (hu (.inr j) (z, 1) (Or.inr rfl))
      · exact absurd rfl hij
    · have h : (u i).comp (c j) = Circle.exp.comp ((φ i).comp (c j)) := ContinuousMap.ext fun z =>
        hφ i _ (mem_iUnion₂.2 ⟨o j, ho, by
          obtain j | j := j
          exacts [⟨_, Or.inr rfl, (h1 j z).symm⟩, ⟨_, Or.inl rfl, (h2 j z).symm⟩]⟩)
      rw [h]
      exact ((id_nullhomotopic ℝ).comp_right Circle.exp).comp_left _

/-- The homology of a retract embeds. -/
theorem pushHomology_comp_injective {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {k : ℕ} {g : C(Y, Z)}
    (hg : Injective ((EdgeTwist.trivial Z R).pushHomology g k)) {j : C(X, Y)} {r : C(Y, X)}
    (hr : r.comp j = .id X) : Injective ((EdgeTwist.trivial Z R).pushHomology (g.comp j) k) := by
  have h : ∀ x : (EdgeTwist.trivial X R).Homology univ k, (EdgeTwist.trivial X R).pushHomology r k
      ((EdgeTwist.trivial Y R).pushHomology j k x) = x := fun x =>
    (pushHomology_comp (EdgeTwist.trivial X R) r j x).symm.trans
      ((by rw [hr] : (EdgeTwist.trivial X R).pushHomology (r.comp j) k x = _).trans
        (pushHomology_id _ x))
  refine fun x y hxy => (h x).symm.trans ((congrArg _ (hg ?_)).trans (h y))
  exact (pushHomology_comp (EdgeTwist.trivial Z R) g j x).symm.trans
    (hxy.trans (pushHomology_comp (EdgeTwist.trivial Z R) g j y))

/-- Maps whose images generate the homology of a larger space, into which that of `X` embeds. -/
theorem iSup_range_pushHomology_eq_top_of_injective {X Y Z ι : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {k : ℕ} {j : C(X, Y)}
    (hj : Injective ((EdgeTwist.trivial Y R).pushHomology j k)) {c : ι → C(Z, X)}
    (h : ⨆ i, LinearMap.range ((EdgeTwist.trivial Y R).pushHomology (j.comp (c i)) k) = ⊤) :
    ⨆ i, LinearMap.range ((EdgeTwist.trivial X R).pushHomology (c i) k) = ⊤ := by
  let L : (EdgeTwist.trivial X R).Homology univ k →ₗ[R] (EdgeTwist.trivial Y R).Homology univ k :=
    (EdgeTwist.trivial Y R).pushHomology j k
  refine top_le_iff.1 ((Submodule.map_le_map_iff_of_injective (f := L) hj _ _).1
    (le_top.trans (h.ge.trans ?_)))
  rw [Submodule.map_iSup]
  refine iSup_mono fun i => ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨_, ⟨x, rfl⟩, (pushHomology_comp _ _ (c i) x).symm⟩

open AbstractSimplicialComplex in
/-- The simplices of a triangulation are contractible. -/
theorem contractibleSpace_simplex {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces) :
    ContractibleSpace (T.simplex s) := by
  obtain ⟨i, hi⟩ := (T.complex.isRelLowerSet_faces hs).1
  have := (convex_closedFace s).contractibleSpace ⟨_, single_mem_closedFace hi⟩
  have h : Subtype.val '' (Subtype.val ⁻¹' closedFace s : Set T.complex.stdRealization) =
      closedFace s :=
    Subtype.image_preimage_coe _ _ ▸ inter_eq_right.2 (closedFace_subset_realization _ hs)
  exact ((T.toHomeomorph.image _).symm.trans ((IsEmbedding.subtypeVal.homeomorphImage _).trans
    (.setCongr h))).contractibleSpace

variable {M N : ClosedFour}

/-- A handle is a local homeomorphism from the torus to the part over the disc, near the two
circles. -/
theorem IsHandle.exists_isLocalHomeomorphOn {f : M.carrier → N.carrier} {D : Set N.carrier}
    {e : HandleModel → M.carrier} (he : IsHandle f D e) :
    ∃ e' : Circle × Circle → ↥(f ⁻¹' D), (∀ p ∈ wedge, (e' p : M.carrier) = e (p, 0)) ∧
      IsLocalHomeomorphOn e' wedge := by
  classical
  obtain ⟨ψ, hψ, hψD, hψe⟩ := he.exists_tube
  have hD : ∀ p ∈ wedge, f (e (p, 0)) ∈ D := fun p hp => by
    obtain ⟨x, hx⟩ := (hψe p hp).self_of_nhds
    exact hx ▸ (hψD _).2 rfl
  let e' : Circle × Circle → ↥(f ⁻¹' D) := fun p =>
    if h : f (e (p, 0)) ∈ D then ⟨e (p, 0), h⟩ else ⟨e (1, 0), hD 1 (Or.inl rfl)⟩
  have he' : ∀ p, f (e (p, 0)) ∈ D → (e' p : M.carrier) = e (p, 0) := fun p hp =>
    congrArg Subtype.val (dif_pos hp)
  refine ⟨e', fun p hp => he' p (hD p hp),
    (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict wedge).2 fun p hp => ?_⟩
  obtain ⟨Φ, hpΦ, hΦ⟩ := he.isLocalDiffeomorphAt p hp
  obtain ⟨O, hOs, hO, hpO⟩ := eventually_nhds_iff.1
    ((Φ.open_source.eventually_mem hpΦ).and (hψe p hp))
  have hi : Continuous fun t : Circle × Circle => ((t, 0) : HandleModel) := by fun_prop
  have hU : ∀ t : (fun t : Circle × Circle => ((t, 0) : HandleModel)) ⁻¹' O,
      (e' t : M.carrier) = e (t, 0) := fun t => he' _ <| by
    obtain ⟨x, hx⟩ := (hOs _ t.2).2
    exact hx ▸ (hψD _).2 rfl
  refine ⟨_, (hO.preimage hi).mem_nhds hpO, IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_induced_rng.2 ?_) (fun t t' h => Subtype.ext ?_) fun W hW => ?_⟩
  · refine (continuousOn_iff_continuous_domRestrict.1
      (Φ.toOpenPartialHomeomorph.continuousOn.comp hi.continuousOn fun t ht => (hOs _ ht).1)).congr
        fun t => ?_
    exact (hΦ (hOs _ t.2).1).symm.trans (hU t).symm
  · refine congrArg Prod.fst (Φ.toOpenPartialHomeomorph.injOn (hOs _ t.2).1 (hOs _ t'.2).1 ?_)
    exact (hΦ (hOs _ t.2).1).symm.trans ((hU t).symm.trans
      ((congrArg Subtype.val h).trans ((hU t').trans (hΦ (hOs _ t'.2).1))))
  · have h1 : IsOpen (Φ '' (((Subtype.val '' W) ×ˢ univ) ∩ O)) :=
      Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        ((((hO.preimage hi).isOpenMap_subtype_val W hW).prod isOpen_univ).inter hO)
        fun q hq => (hOs q hq.2).1
    convert h1.preimage (continuous_subtype_val (p := (· ∈ f ⁻¹' D))) using 1
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(t, 0), ⟨⟨⟨t, ht, rfl⟩, mem_univ _⟩, t.2⟩, (hΦ (hOs _ t.2).1).symm.trans (hU t).symm⟩
    · rintro ⟨⟨_, v⟩, ⟨⟨⟨t, ht, rfl⟩, -⟩, hO⟩, h⟩
      have h2 := (hΦ (hOs _ hO).1).trans h
      obtain ⟨x, hx⟩ := (hOs _ hO).2
      have h3 : v = 0 := (hψD (x, v)).1 (hx ▸ h2 ▸ y.2)
      subst h3
      exact ⟨t, ht, Subtype.ext ((hU t).trans h2)⟩

/-- **The curves of the handles generate the first homology of the open surface** over a disc `D`.
The open surface is the part over the core of a tube, and the map is one to one over the rest
of `D`. -/
theorem exists_iSup_range_pushHomology_eq_top {f : C(M.carrier, N.carrier)} {D : Set N.carrier}
    [ContractibleSpace D] {g : ℕ} {e : Fin g → HandleModel → M.carrier}
    (hF : Surface.IsOfType ↥(f ⁻¹' D) g 1 0) (he : ∀ i, IsHandle f D (e i))
    (hd : Pairwise fun i j => Disjoint ((fun p => e i (p, 0)) '' wedge)
      ((fun p => e j (p, 0)) '' wedge)) {φ : CellModel 2 2 → N.carrier} (hφ : IsCellTube N φ)
    (hφD : ∀ p, φ p ∈ D ↔ p.2 = 0) (hs : ∀ q ∈ D, q ∉ range φ → IsStandardAt f q)
    (hφe : ∀ i, ∀ p ∈ wedge, f (e i (p, 0)) ∈ range φ) :
    ∃ c : Fin g ⊕ Fin g → C(Circle, ↥(f ⁻¹' (φ '' {p | p.2 = 0}))),
      (∀ i z, (c (.inl i) z : M.carrier) = e i ((z, 1), 0)) ∧
      (∀ i z, (c (.inr i) z : M.carrier) = e i ((1, z), 0)) ∧
      ⨆ i, LinearMap.range ((EdgeTwist.trivial _ R).pushHomology (c i) 1) = ⊤ := by
  choose e' he' hl using fun i => (he i).exists_isLocalHomeomorphOn
  obtain ⟨x₀⟩ := hF.nonempty
  have : Nonempty M.carrier := ⟨x₀⟩
  -- the two parts of the disc
  let f' : C(↥(f ⁻¹' D), D) := f.restrictPreimage D
  let U : Set D := {y | (y : N.carrier) ∈ range φ}
  let V : Set D := {y | IsStandardAt f y}
  have hV := isOpen_setOf_isStandardAt f.continuous
  obtain ⟨h, hfh, hhf, hh⟩ := IsStandardOver.exists_inverse (fun q hq => hq) hV
  let s : C(V, ↥(f ⁻¹' D)) := ⟨fun y => ⟨h y,
      show f (h y) ∈ D from mem_of_eq_of_mem (hfh _ y.2) y.1.2⟩,
    Continuous.subtype_mk (continuous_iff_continuousAt.2 fun y =>
      (hh _ y.2).1.contMDiffAt.continuousAt.comp (f := fun y : V => ((y : D) : N.carrier))
        (by fun_prop)) _⟩
  let E : U ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun y => (invFun φ y).1
      invFun := fun x => ⟨⟨φ (x, 0), (hφD _).2 rfl⟩, mem_range_self _⟩
      left_inv := by
        rintro ⟨⟨y, hy⟩, p, hp⟩
        obtain rfl : φ p = y := hp
        refine Subtype.ext (Subtype.ext ?_)
        change φ ((invFun φ (φ p)).1, 0) = φ p
        rw [leftInverse_invFun hφ.injective p, ← (hφD p).1 hy]
      right_inv := fun x => congrArg Prod.fst (leftInverse_invFun hφ.injective (x, 0))
      continuous_toFun := continuous_fst.comp (hφ.continuousOn_invFun.comp_continuous
        (by fun_prop) fun y => y.2)
      continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
        (hφ.isLocalDiffeomorph.contMDiff.continuous.comp (.prodMk_left _)) _) _ }
  have : ContractibleSpace U := E.contractibleSpace
  have hinj := pushHomology_preimage_injective (R := R) (k := 0) (f := f') (U := U) (V := V)
    (hφ.isOpen_range.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
    (eq_univ_iff_forall.2 fun y => or_iff_not_imp_left.2 (hs y y.2)) (s := s)
    (fun y => Subtype.ext (hfh _ y.2)) fun x hx => Subtype.ext (hhf _ hx)
  -- the open surface
  have hU : ∀ y : ↥(f ⁻¹' D), f y ∈ range φ → f y ∈ φ '' {p | p.2 = 0} := fun y ⟨p, hp⟩ =>
    ⟨p, (hφD p).1 (hp ▸ y.2), hp⟩
  have hD : ∀ y ∈ f ⁻¹' (φ '' {p | p.2 = 0}), f y ∈ D := fun y ⟨p, hp, h⟩ => h ▸ (hφD p).2 hp
  let j : C(↥(f ⁻¹' (φ '' {p | p.2 = 0})), ↥(f' ⁻¹' U)) :=
    ⟨fun y => ⟨⟨y, hD y y.2⟩, image_subset_range _ _ y.2⟩, by fun_prop⟩
  let k : C(↥(f' ⁻¹' U), ↥(f ⁻¹' (φ '' {p | p.2 = 0}))) := ⟨fun y => ⟨y.1, hU y.1 y.2⟩, by fun_prop⟩
  let c (i) (u : C(Circle, Circle × Circle)) (hu : ∀ z, u z ∈ wedge) :
      C(Circle, ↥(f ⁻¹' (φ '' {p | p.2 = 0}))) := ⟨fun z => ⟨e' i (u z), hU _ (by
        rw [he' i _ (hu z)]
        exact hφe i _ (hu z))⟩, Continuous.subtype_mk (continuous_subtype_val.comp
          (continuous_iff_continuousAt.2 fun z =>
            ((hl i).continuousAt (hu z)).comp u.continuous.continuousAt)) _⟩
  let c' : Fin g ⊕ Fin g → C(Circle, ↥(f ⁻¹' (φ '' {p | p.2 = 0}))) :=
    Sum.elim (fun i => c i ⟨(·, 1), by fun_prop⟩ fun _ => Or.inr rfl)
      fun i => c i ⟨(1, ·), by fun_prop⟩ fun _ => Or.inl rfl
  refine ⟨c', fun i z => he' i _ (Or.inr rfl), fun i z => he' i _ (Or.inl rfl), ?_⟩
  refine iSup_range_pushHomology_eq_top_of_injective R
    (pushHomology_comp_injective R hinj (j := j) (r := k) rfl) ?_
  refine iSup_range_pushHomology_handles_eq_top R hF hl (fun i x hx y hy h => (he i).injOn hx hy ?_)
    (fun i j hij => disjoint_left.2 ?_) (fun _ _ => rfl) fun _ _ => rfl
  · exact (he' i x hx).symm.trans ((congrArg Subtype.val h).trans (he' i y hy))
  · rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
    exact disjoint_left.1 (hd hij) ⟨x, hx, rfl⟩
      ⟨y, hy, (he' j y hy).symm.trans ((congrArg Subtype.val h).trans (he' i x hx))⟩

end HandleCalculus.Gompf
