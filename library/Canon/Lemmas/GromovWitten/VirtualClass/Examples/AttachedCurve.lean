/-
The sphere with a curve attached at a point, as a stable map of degree one.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.Hausdorff
import Canon.Lemmas.GromovWitten.VirtualClass.LimitMap
import Canon.Lemmas.StableMappingClass.Recon.Comparison.ExtraMarkContinuity

/-!
# A curve attached to the sphere

Let a stable curve with one marked point be joined to the sphere at a point `p`.  The map that is
the identity on the sphere and constant on the curve is a stable map of degree one.  Its class
depends continuously on the class of the curve and on `p`, and it determines both.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.IsAttached`: the stable map is of this kind.
* `GromovWitten.FixedMaps.StableMap.attach`: the class of the stable map.

## Main results

* `GromovWitten.FixedMaps.StableMap.attach_eq`: the values of the map `attach`.
* `GromovWitten.FixedMaps.StableMap.isClosedEmbedding_attach`: it is a closed embedding.
* `GromovWitten.FixedMaps.StableMap.attach_gl_smul`: it commutes with the Möbius transformations.
-/

open Function Set Topology OnePoint StableMappingClass.Moduli StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps.StableMap

variable {g : ℕ} {E E' : StableNodalCurve g 1} {p p' : OnePoint ℂ} {q : Fin 3 → OnePoint ℂ}
  {f f' : StableMap g 0 1} {C D : StableNodalCurve g (0 + 3 * 1)}

/-- The nodes of the curve `E` attached to the sphere at the point `p`. -/
def attachedPairs (E : StableNodalCurve g 1) (p : OnePoint ℂ) :
    Set (Sym2 (E.carrier ⊕ OnePoint ℂ)) :=
  Sym2.map Sum.inl '' E.nodePairs ∪ {s(Sum.inl (E.mark 0), Sum.inr p)}

/-- The stable map `f` is **the sphere with the curve `E` attached** at the point `p`: the identity
on the sphere, and constant on `E`. -/
def IsAttached (f : StableMap g 0 1) (E : StableNodalCurve g 1) (p : OnePoint ℂ) : Prop :=
  ∃ e : RiemannSurface.Biholomorph (E.carrier ⊕ OnePoint ℂ) f.curve.carrier,
    Sym2.map e.toEquiv '' attachedPairs E p = f.curve.nodePairs ∧
      ∀ y, f.toFun (e.toEquiv y) = Sum.elim (fun _ => p) id y

/-- The class of a sphere with a further marked point is that of the sphere with four points. -/
theorem isPresented_snoc {S : StableNodalCurve 0 3} (hS : S.nodes = 0)
    {ε : RiemannSurface.Biholomorph (OnePoint ℂ) S.carrier} (hm : ∀ i, S.mark i = ε.toEquiv (q i))
    (hp : p ∉ range q) {B : StableNodalCurve 0 4}
    (hB : extraMarkClass S (ε.toEquiv p) = .mk B) :
    IsPresented B (∅ : Set (Sym2 (OnePoint ℂ))) (Fin.snoc q p) := by
  obtain ⟨B', -, hB', hBp⟩ := exists_presented_extraMark hS (x := ε.toEquiv p)
    (fun ⟨i, hi⟩ => hp ⟨i, ε.toEquiv.injective ((hm i).symm.trans hi)⟩) (by norm_num)
  convert (hB'.of_mk_eq (hBp.symm.trans hB)).map (biholSymm ε) using 1
  · rw [image_empty]
  · rw [Fin.comp_snoc]
    congr 1
    · exact funext fun i => ((ε.toEquiv.symm_apply_eq).2 (hm i)).symm
    · exact (ε.toEquiv.symm_apply_apply p).symm

/-- A curve of genus `g` with one marked point is glued to one of genus zero with four: the other
three marked points remain. -/
theorem exists_glueSepMap_eq {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
    (E : StableNodalCurve g 1) {B : StableNodalCurve 0 4} {P : Set (Sym2 Y)} {b : Fin 4 → Y}
    (hB : IsPresented B P b) : ∃ (D : StableNodalCurve g (0 + 3 * 1))
      (e : RiemannSurface.Biholomorph (E.carrier ⊕ Y) D.carrier),
      glueSepMap (n₁ := 0) (n₂ := 3) (Nat.add_zero g) rfl (.mk E, .mk B) = .mk D ∧
        Sym2.map e.toEquiv '' (Sym2.map Sum.inl '' E.nodePairs ∪ Sym2.map Sum.inr '' P ∪
          {s(Sum.inl (E.mark 0), Sum.inr (b (Fin.last 3)))}) = D.nodePairs ∧
          ∀ i j, D.mark (Fin.natAdd 0 (finProdFinEquiv (i, j))) =
            e.toEquiv (Sum.inr (b i.castSucc)) := by
  obtain ⟨D, hD, e, he, hm⟩ := exists_presented_glueSepMap (isPresented_self E) hB
    (Nat.add_zero g) (n₁ := 0) (n₂ := 3) (n := 0 + 3 * 1) rfl
  refine ⟨D, e, hD, he, fun i j => ?_⟩
  have hi : Fin.natAdd 0 (finProdFinEquiv (i, j)) = (Fin.natAdd 0 i : Fin (0 + 3)) :=
    Fin.ext (by simp [finProdFinEquiv])
  rw [hm, hi]
  change e.toEquiv (Sum.elim _ _ (finSumFinEquiv.symm (Fin.natAdd 0 i))) = _
  rw [finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]

/-- **A curve attached to the sphere with three marked points** is a gluing of the curve and the
sphere with four points. -/
theorem exists_glueSepMap_eq_of_snoc (E : StableNodalCurve g 1) {B : StableNodalCurve 0 4}
    (hB : IsPresented B (∅ : Set (Sym2 (OnePoint ℂ))) (Fin.snoc q p)) :
    ∃ (D : StableNodalCurve g (0 + 3 * 1))
      (e : RiemannSurface.Biholomorph (E.carrier ⊕ OnePoint ℂ) D.carrier),
      glueSepMap (n₁ := 0) (n₂ := 3) (Nat.add_zero g) rfl (.mk E, .mk B) = .mk D ∧
        Sym2.map e.toEquiv '' attachedPairs E p = D.nodePairs ∧
          ∀ i j, D.mark (Fin.natAdd 0 (finProdFinEquiv (i, j))) = e.toEquiv (Sum.inr (q i)) := by
  obtain ⟨D, e, hD, he, hm⟩ := exists_glueSepMap_eq E hB
  rw [image_empty, union_empty, Fin.snoc_last] at he
  exact ⟨D, e, hD, he, fun i j => (hm i j).trans (by rw [Fin.snoc_castSucc])⟩

/-- **The sphere with three marked points and a curve attached** depends continuously on the curve
and on the point. -/
theorem exists_continuous_curve (hq : Injective q) :
    ∃ G : C(StableNodalCurve.Moduli g 1 × OnePoint ℂ, StableNodalCurve.Moduli g (0 + 3 * 1)),
      ∀ (E : StableNodalCurve g 1), ∀ p ∉ range q, ∃ (D : StableNodalCurve g (0 + 3 * 1))
        (e : RiemannSurface.Biholomorph (E.carrier ⊕ OnePoint ℂ) D.carrier),
        G (.mk E, p) = .mk D ∧ Sym2.map e.toEquiv '' attachedPairs E p = D.nodePairs ∧
          ∀ i j, D.mark (Fin.natAdd 0 (finProdFinEquiv (i, j))) = e.toEquiv (Sum.inr (q i)) := by
  obtain ⟨S, ε, hS, hm⟩ := exists_smooth_of_connected (X := OnePoint ℂ) (g := 0)
    (genus_eq_zero_of_homeomorph (Homeomorph.refl (OnePoint ℂ))) (by norm_num) q hq
  refine ⟨(glueSepMap (n₁ := 0) (n₂ := 3) (Nat.add_zero g) rfl).comp
    ⟨fun x => (x.1, extraMarkClass S (ε.toEquiv x.2)), continuous_fst.prodMk
      ((continuous_extraMarkClass hS (by norm_num)).comp
        (ε.mdifferentiable_toFun.continuous.comp continuous_snd))⟩, fun E p hp => ?_⟩
  obtain ⟨B, hB⟩ := exists_mk_eq (extraMarkClass S (ε.toEquiv p))
  obtain ⟨D, e, hD, h⟩ := exists_glueSepMap_eq_of_snoc E (isPresented_snoc hS hm hp hB.symm)
  rw [hB] at hD
  exact ⟨D, e, hD, h⟩

/-- A map that is constant on `E` and the identity on the sphere has one value at every node. -/
theorem eq_of_mem_attachedPairs {a b : E.carrier ⊕ OnePoint ℂ} (h : s(a, b) ∈ attachedPairs E p) :
    Sum.elim (fun _ => p) id a = Sum.elim (fun _ => p) id b := by
  rcases h with ⟨z, -, hz⟩ | hz
  · induction z using Sym2.ind with
    | h x y => exact apply_eq_of_mk_eq hz rfl
  · exact apply_eq_of_mk_eq (mem_singleton_iff.1 hz).symm rfl

/-- **The marked sphere with a curve attached is the fibre curve** of such a stable map. -/
theorem exists_isAttached_isFibreCurve (hq : Injective q) (hp : p ∉ range q)
    {e : RiemannSurface.Biholomorph (E.carrier ⊕ OnePoint ℂ) D.carrier}
    (he : Sym2.map e.toEquiv '' attachedPairs E p = D.nodePairs)
    (hm : ∀ i j, D.mark (Fin.natAdd 0 (finProdFinEquiv (i, j))) = e.toEquiv (Sum.inr (q i))) :
    ∃ f, IsAttached f E p ∧ IsFibreCurve f q D := by
  obtain ⟨F, hF⟩ : ∃ F, F = Sum.elim (fun _ : E.carrier => p) id ∘ e.toEquiv.symm := ⟨_, rfl⟩
  have hFe (y) : F (e.toEquiv y) = Sum.elim (fun _ => p) id y := by simp [hF]
  have hpre (r : OnePoint ℂ) (hr : r ≠ p) : F ⁻¹' {r} = {e.toEquiv (Sum.inr r)} := by
    ext x
    obtain ⟨y | z, rfl⟩ := e.toEquiv.surjective x
    · simpa [hFe] using hr.symm
    · simp [hFe]
  have hfib : IsFibreMap D q F := by
    refine ⟨hF ▸ (mdifferentiable_sumElim mdifferentiable_const mdifferentiable_id).comp
      e.mdifferentiable_invFun, fun k => ?_, (finite_singleton p).subset fun r hr => ?_,
        fun i => ?_⟩
    · obtain ⟨z, hz, hk⟩ := he.ge (mem_range_self k)
      induction z using Sym2.ind with
      | h a b => exact apply_eq_of_mk_eq hk (by rw [hFe, hFe, eq_of_mem_attachedPairs hz])
    · by_contra h
      exact hr (by rw [hpre r h, ncard_singleton])
    · simp only [hm, range_const, hpre _ fun h => hp ⟨i, h⟩]
  have hinj (j) : ∃ U ∈ 𝓝 (D.mark (Fin.natAdd 0 (finProdFinEquiv (0, j)))), InjOn F U := by
    refine ⟨e.toEquiv '' range Sum.inr, ?_, ?_⟩
    · rw [hm]
      exact ((biholHomeomorph e).isOpenMap _ IsOpenEmbedding.inr.isOpen_range).mem_nhds
        (mem_image_of_mem _ (mem_range_self _))
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩ _ ⟨_, ⟨y, rfl⟩, rfl⟩ h
      rw [hFe, hFe] at h
      exact congrArg (fun z => e.toEquiv (Sum.inr z)) h
  obtain ⟨f, hf⟩ := exists_isFibreCurve_of_map D hfib.mdifferentiable hfib.node_eq hfib.preimage_eq
    hinj
  obtain ⟨e', h1, -, h3⟩ := hf.exists_isFibreMap
  refine ⟨f, ⟨biholTrans e e', ?_, fun y => ?_⟩, hf⟩
  · rw [← h1, ← he, ← image_comp]
    simp [biholTrans, Sym2.map_map, comp_def]
  · exact (congrFun (h3.eq hq one_pos hfib) (e.toEquiv y)).trans (hFe y)

/-- There are three points of the sphere off a finite set. -/
theorem exists_injective_notMem {s : Set (OnePoint ℂ)} (hs : s.Finite) :
    ∃ q : Fin 3 → OnePoint ℂ, Injective q ∧ ∀ i, q i ∉ s :=
  ⟨fun i => hs.infinite_compl.natEmbedding _ i, fun _ _ hij => Fin.ext
    ((hs.infinite_compl.natEmbedding _).injective (Subtype.ext hij)),
    fun i => (hs.infinite_compl.natEmbedding _ i).2⟩

/-- **Every curve can be attached at every point.** -/
theorem exists_isAttached (E : StableNodalCurve g 1) (p : OnePoint ℂ) :
    ∃ f, IsAttached f E p := by
  obtain ⟨q, hq, hp⟩ := exists_injective_notMem (finite_singleton p)
  replace hp : p ∉ range q := fun ⟨i, hi⟩ => hp i hi
  obtain ⟨G, hG⟩ := exists_continuous_curve (g := g) hq
  obtain ⟨D, e, -, he, hm⟩ := hG E p hp
  obtain ⟨f, hf, -⟩ := exists_isAttached_isFibreCurve hq hp he hm
  exact ⟨f, hf⟩

/-- The stable map with a given curve attached at a given point is unique. -/
theorem IsAttached.toModuli_eq (h : IsAttached f E p) (h' : IsAttached f' E p) :
    f.toModuli = f'.toModuli := by
  obtain ⟨e, h1, h2⟩ := h
  obtain ⟨e', h1', h2'⟩ := h'
  refine toModuli_eq_iff.2 ⟨biholTrans (biholSymm e) e', ?_, fun i => i.elim0, fun x => ?_⟩
  · rw [← h1, ← h1', ← image_comp]
    simp [biholTrans, biholSymm, Sym2.map_map, comp_def]
  · obtain ⟨y, rfl⟩ := e.toEquiv.surjective x
    rw [h2, ← h2']
    exact congrArg (fun z => f'.toFun (e'.toEquiv z)) (e.toEquiv.symm_apply_apply y)

/-- A curve is not attached at a point over which there is a fibre curve. -/
theorem IsAttached.notMem_range (h : IsAttached f E p) (hC : IsFibreCurve f q C) :
    p ∉ range q := by
  rintro ⟨i, rfl⟩
  obtain ⟨e, -, h2⟩ := h
  obtain ⟨x, hx⟩ := ncard_eq_one.1 (hC.isRegularValue i).1
  exact Sum.inl_ne_inr (e.toEquiv.injective ((hx.le (h2 (Sum.inl (E.mark 0)))).trans
    (hx.le (h2 (Sum.inr (q i)))).symm))

/-- A stable map of degree one has one fibre curve over three points. -/
theorem IsFibreCurve.mk_eq (h : IsFibreCurve f q C) (h' : IsFibreCurve f q D) :
    StableNodalCurve.Moduli.mk C = .mk D := by
  obtain ⟨e, h1, -, h3⟩ := h
  obtain ⟨e', h1', -, h3'⟩ := h'
  refine mk_eq_mk_iff.2 ⟨biholTrans e (biholSymm e'), ?_, fun j => ?_⟩
  · rw [← (Sym2.map.injective e'.toEquiv.injective).image_injective.eq_iff, h1', ← h1, ← image_comp]
    simp [biholTrans, biholSymm, Sym2.map_map, comp_def]
  · induction j using Fin.addCases with
    | left j => exact j.elim0
    | right j =>
      obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective j
      obtain ⟨l, hl⟩ := ((h3' i).symm.trans (h3 i)).le (mem_range_self k)
      rw [Subsingleton.elim l k] at hl
      exact ((e'.toEquiv.symm_apply_eq).2 hl).symm

/-- **The fibre curves** of the sphere with a curve attached depend continuously on the curve and
on the point. -/
theorem exists_continuous_fibreCurve (hq : Injective q) :
    ∃ G : C(StableNodalCurve.Moduli g 1 × OnePoint ℂ, StableNodalCurve.Moduli g (0 + 3 * 1)),
      ∀ {f E p}, IsAttached f E p →
        ∀ x, (∃ C, IsFibreCurve f q C ∧ .mk C = x) ↔ p ∉ range q ∧ G (.mk E, p) = x := by
  obtain ⟨G, hG⟩ := exists_continuous_curve (g := g) hq
  refine ⟨G, fun {f E p} h x => ?_⟩
  have key (hp : p ∉ range q) : ∃ D, IsFibreCurve f q D ∧ G (.mk E, p) = .mk D := by
    obtain ⟨D, e, hD, he, hm⟩ := hG E p hp
    obtain ⟨f', h', hf'⟩ := exists_isAttached_isFibreCurve hq hp he hm
    exact ⟨D, hf'.of_toModuli_eq (h'.toModuli_eq h), hD⟩
  constructor
  · rintro ⟨C, hC, rfl⟩
    have hp := h.notMem_range hC
    obtain ⟨D, hD, hGD⟩ := key hp
    exact ⟨hp, hGD.trans (hD.mk_eq hC)⟩
  · rintro ⟨hp, rfl⟩
    obtain ⟨D, hD, hGD⟩ := key hp
    exact ⟨D, hD, hGD.symm⟩

/-- Every class of a curve can be attached at every point. -/
theorem exists_isAttached_mk (x : StableNodalCurve.Moduli g 1 × OnePoint ℂ) :
    ∃ f E, IsAttached f E x.2 ∧ StableNodalCurve.Moduli.mk E = x.1 := by
  obtain ⟨E, hE⟩ := exists_mk_eq x.1
  obtain ⟨f, hf⟩ := exists_isAttached E x.2
  exact ⟨f, E, hf, hE⟩

/-- **The sphere with a curve attached at a point**, as a class of stable maps that depends on the
class of the curve and on the point. -/
def attach : C(StableNodalCurve.Moduli g 1 × OnePoint ℂ, Moduli g 0 1) where
  toFun x := (exists_isAttached_mk x).choose.toModuli
  continuous_toFun := by
    refine continuous_generateFrom_iff.2 ?_
    rintro _ ⟨q, O, hq, hO, rfl⟩
    obtain ⟨G, hG⟩ := exists_continuous_fibreCurve (g := g) hq
    convert ((finite_range q).isClosed.isOpen_compl.preimage continuous_snd).inter
      (hO.preimage G.continuous) using 1
    ext x
    obtain ⟨E, hf, hE⟩ := (exists_isAttached_mk x).choose_spec
    have key := hG hf
    rw [hE] at key
    constructor
    · rintro ⟨f, C, hfx, hC, hCO⟩
      obtain ⟨hp, hGC⟩ := (key _).1 ⟨C, hC.of_toModuli_eq hfx, rfl⟩
      exact ⟨hp, (congrArg (· ∈ O) hGC).mpr hCO⟩
    · rintro ⟨hp, hx⟩
      obtain ⟨C, hC, hCx⟩ := (key _).2 ⟨hp, rfl⟩
      exact ⟨_, C, rfl, hC, hCx ▸ hx⟩

theorem attach_eq (h : IsAttached f E p) : attach (.mk E, p) = f.toModuli := by
  obtain ⟨E', h', hE⟩ := (exists_isAttached_mk (StableNodalCurve.Moduli.mk E, p)).choose_spec
  obtain ⟨q, hq, hp⟩ := exists_injective_notMem (finite_singleton p)
  replace hp : p ∉ range q := fun ⟨i, hi⟩ => hp i hi
  obtain ⟨G, hG⟩ := exists_continuous_fibreCurve (g := g) hq
  obtain ⟨C, hC, hCG⟩ := (hG h _).2 ⟨hp, rfl⟩
  obtain ⟨D, hD, hDG⟩ := (hG h' _).2 ⟨hp, rfl⟩
  refine hD.toModuli_eq hq one_pos hC (hDG.trans ?_)
  rw [hE, hCG]

/-- The nodes of the attached curve itself. -/
theorem map_inl_mem_attachedPairs {z : Sym2 E.carrier} :
    Sym2.map Sum.inl z ∈ attachedPairs E p ↔ z ∈ E.nodePairs := by
  rw [attachedPairs, mem_union, (Sym2.map.injective Sum.inl_injective).mem_set_image,
    or_iff_left fun h => ?_]
  obtain ⟨x, -, hx⟩ := Sym2.mem_map.1 ((mem_singleton_iff.1 h).ge (Sym2.mem_mk_right _ _))
  exact Sum.inl_ne_inr hx

/-- The node between the attached curve and the sphere. -/
theorem mk_inl_inr_mem_attachedPairs {x : E.carrier} {z : OnePoint ℂ} :
    s(Sum.inl x, Sum.inr z) ∈ attachedPairs E p ↔ x = E.mark 0 ∧ z = p := by
  rw [attachedPairs, mem_union, or_iff_right, mem_singleton_iff, Sym2.eq_iff]
  · simp
  · rintro ⟨w, -, hw⟩
    obtain ⟨y, -, hy⟩ := Sym2.mem_map.1 (hw.ge (Sym2.mem_mk_right _ _))
    exact Sum.inl_ne_inr hy

/-- **The attached curve and its point are determined** by the stable map. -/
theorem IsAttached.eq_and_mk_eq (h : IsAttached f E p) (h' : IsAttached f E' p') :
    p = p' ∧ StableNodalCurve.Moduli.mk E = .mk E' := by
  obtain ⟨e, h1, h2⟩ := h
  obtain ⟨e', h1', h2'⟩ := h'
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = biholTrans e (biholSymm e') := ⟨_, rfl⟩
  have hσe (y) : e'.toEquiv (σ.toEquiv y) = e.toEquiv y := by
    rw [hσ]
    exact e'.toEquiv.apply_symm_apply _
  have hpairs (z) : Sym2.map σ.toEquiv z ∈ attachedPairs E' p' ↔ z ∈ attachedPairs E p := by
    rw [← (Sym2.map.injective e'.toEquiv.injective).mem_set_image, h1', ← h1, Sym2.map_map,
      show e'.toEquiv ∘ σ.toEquiv = e.toEquiv from funext hσe,
      (Sym2.map.injective e.toEquiv.injective).mem_set_image]
  have hF (y) : Sum.elim (fun _ => p') id (σ.toEquiv y) = Sum.elim (fun _ => p) id y := by
    rw [← h2, ← h2', hσe]
  -- the isomorphism is the identity on the sphere
  have hr (z) : σ.toEquiv (Sum.inr z) = Sum.inr z := by
    refine congrFun (Continuous.ext_on (dense_compl_singleton p')
      (σ.mdifferentiable_toFun.continuous.comp continuous_inr) continuous_inr fun z hz => ?_) z
    have hz' := hF (Sum.inr z)
    change σ.toEquiv (Sum.inr z) = Sum.inr z
    generalize σ.toEquiv (Sum.inr z) = y at hz' ⊢
    rcases y with y | y
    · exact absurd hz'.symm hz
    · exact congrArg Sum.inr hz'
  have hl (x) : ∃ y, σ.toEquiv (Sum.inl x) = Sum.inl y := by
    rcases hx : σ.toEquiv (Sum.inl x) with y | y
    · exact ⟨y, rfl⟩
    · exact absurd (σ.toEquiv.injective (hx.trans (hr y).symm)) Sum.inl_ne_inr
  choose φ hφ using hl
  have hp : p = p' := by
    have := hF (Sum.inl (E.mark 0))
    rw [hφ] at this
    exact this.symm
  -- so it restricts to an isomorphism of the attached curves
  have hφl : IsOpenEmbedding φ := by
    refine .of_comp _ (IsOpenEmbedding.inl (Y := OnePoint ℂ)) ?_
    rw [show Sum.inl ∘ φ = σ.toEquiv ∘ Sum.inl from funext fun x => (hφ x).symm]
    exact (biholHomeomorph σ).isOpenEmbedding.comp IsOpenEmbedding.inl
  have hφs : Surjective φ := fun y => by
    obtain ⟨x | z, hx⟩ := σ.toEquiv.surjective (Sum.inl y)
    · exact ⟨x, Sum.inl_injective ((hφ x).symm.trans hx)⟩
    · exact absurd (hx.symm.trans (hr z)) Sum.inl_ne_inr
  have hφd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ := fun x => by
    have : Nonempty E'.carrier := ⟨φ x⟩
    have hi := mdifferentiableOn_invFun (X := E'.carrier) (Y := E'.carrier ⊕ OnePoint ℂ)
      ((ContMDiff.inl (n := 1)).mdifferentiable one_ne_zero) IsOpenEmbedding.inl
    refine (((hi _ ⟨φ x, rfl⟩).mdifferentiableAt (IsOpenEmbedding.inl.isOpen_range.mem_nhds
      ⟨φ x, rfl⟩)).comp_of_eq x ((σ.mdifferentiable_toFun.comp
        ((ContMDiff.inl (n := 1)).mdifferentiable one_ne_zero)) x) (hφ x)).congr_of_eventuallyEq
          (.of_forall fun y => ?_)
    exact ((congrArg _ (hφ y)).trans (leftInverse_invFun Sum.inl_injective (φ y))).symm
  obtain ⟨ε, hε⟩ := exists_biholomorph_of_bijective hφd hφl ⟨hφl.injective, hφs⟩
  have hmap (z : Sym2 E.carrier) : Sym2.map φ z ∈ E'.nodePairs ↔ z ∈ E.nodePairs := by
    rw [← map_inl_mem_attachedPairs (p := p'), ← map_inl_mem_attachedPairs (p := p), ← hpairs,
      Sym2.map_map, Sym2.map_map]
    exact iff_of_eq (congrArg (Sym2.map · z ∈ _) (funext fun x => (hφ x).symm))
  refine ⟨hp, mk_eq_mk_iff.2 ⟨ε, ?_, fun i => ?_⟩⟩
  · rw [hε]
    ext w
    induction w using Sym2.ind with
    | h a b =>
      obtain ⟨x, rfl⟩ := hφs a
      obtain ⟨y, rfl⟩ := hφs b
      rw [← Sym2.map_mk, (Sym2.map.injective hφl.injective).mem_set_image, hmap]
  · rw [hε, Subsingleton.elim i 0]
    refine ((mk_inl_inr_mem_attachedPairs (p := p') (z := p)).1 ?_).1.symm
    rw [← hφ, ← hr, ← Sym2.map_mk, hpairs]
    exact mk_inl_inr_mem_attachedPairs.2 ⟨rfl, rfl⟩

/-- Isomorphic stable maps have the same curve attached. -/
theorem IsAttached.of_toModuli_eq (h : IsAttached f E p) (hf : f.toModuli = f'.toModuli) :
    IsAttached f' E p := by
  obtain ⟨e, h1, h2⟩ := h
  obtain ⟨a, h3, -, h4⟩ := toModuli_eq_iff.1 hf
  refine ⟨biholTrans e a, ?_, fun y => (h4 _).trans (h2 y)⟩
  rw [← h3, ← h1, ← image_comp]
  simp [biholTrans, Sym2.map_map, comp_def]

/-- **The space of attached curves is closed** in the space of stable maps, and it is the product of
the space of curves and the sphere. -/
theorem isClosedEmbedding_attach : IsClosedEmbedding (attach (g := g)) := by
  have := compactSpace_moduli g 1
  have := t2Space_stableMaps (g := g) (n := 0) one_pos
  refine attach.continuous.isClosedEmbedding fun x y hxy => ?_
  obtain ⟨f, E, hf, hE⟩ := exists_isAttached_mk x
  obtain ⟨f', E', hf', hE'⟩ := exists_isAttached_mk y
  have hx := attach_eq hf
  have hy := attach_eq hf'
  rw [hE] at hx
  rw [hE'] at hy
  obtain ⟨h1, h2⟩ := (hf.of_toModuli_eq (hx.symm.trans (hxy.trans hy))).eq_and_mk_eq hf'
  exact Prod.ext (hE.symm.trans (h2.trans hE')) h1

/-- A Möbius transformation moves the point at which the curve is attached. -/
theorem IsAttached.gl_smul (h : IsAttached f E p) (A : GL (Fin 2) ℂ) :
    IsAttached (A • f) E (A • p) := by
  obtain ⟨e, h1, h2⟩ := h
  have hd (B : GL (Fin 2) ℂ) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (Sum.map id (B • ·) : E.carrier ⊕ OnePoint ℂ → E.carrier ⊕ OnePoint ℂ) :=
    mdifferentiable_sumElim ((ContMDiff.inl (n := 1)).mdifferentiable one_ne_zero)
      (((ContMDiff.inr (n := 1)).mdifferentiable one_ne_zero).comp (mdifferentiable_smul B))
  let a : RiemannSurface.Biholomorph (E.carrier ⊕ OnePoint ℂ) (E.carrier ⊕ OnePoint ℂ) :=
    { toEquiv := (Equiv.refl E.carrier).sumCongr (MulAction.toPerm A⁻¹)
      mdifferentiable_toFun := hd A⁻¹
      mdifferentiable_invFun := hd A⁻¹⁻¹ }
  have ha : Sym2.map a.toEquiv '' attachedPairs E (A • p) = attachedPairs E p := by
    rw [attachedPairs, image_union, image_singleton, ← image_comp, Sym2.map_mk, attachedPairs]
    simp [a, Sym2.map_map, comp_def]
  refine ⟨biholTrans a e, ?_, fun y => ?_⟩
  · refine Eq.trans ?_ h1
    rw [← ha, ← image_comp]
    simp only [comp_def, Sym2.map_map]
    rfl
  · refine (congrArg (A • ·) (h2 (a.toEquiv y))).trans ?_
    rcases y with y | z
    · rfl
    · exact smul_inv_smul A z

/-- **The sphere with a curve attached** is moved with the point by Möbius transformations. -/
theorem attach_gl_smul (A : GL (Fin 2) ℂ) (x : StableNodalCurve.Moduli g 1) (p : OnePoint ℂ) :
    attach (x, A • p) = A • attach (x, p) := by
  obtain ⟨f, E, hf, rfl⟩ := exists_isAttached_mk (x, p)
  rw [attach_eq (hf.gl_smul A), attach_eq hf]
  rfl

end GromovWitten.FixedMaps.StableMap
