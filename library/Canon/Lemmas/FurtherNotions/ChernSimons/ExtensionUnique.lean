/-
Uniqueness of the extension of the Chern–Simons lines to bordered fields.
-/
import Canon.ChernSimons.Classical.BorderedCategory
import Canon.ChernSimons.Classical.LineExtension
import Canon.Lemmas.ChernSimons.LineOperations
import Canon.Lemmas.FurtherTheory.ChernSimons.BorderedUnion
import Canon.Lemmas.FurtherTheory.ChernSimons.Caps
import Canon.Lemmas.FurtherTheory.ChernSimons.TrivialisationChange
import Canon.Lemmas.FurtherNotions.ChernSimons.SectionOverCurve

/-!
# Uniqueness of the extension of the Chern–Simons lines

For a simply connected group two extensions of the Chern–Simons lines to bordered fields have the
same lines and the same structure maps: the isometries that keep the invariant sections are
compatible with isomorphisms of fields, the lines of closed surfaces, the empty surface, disjoint
unions, reversal of the orientation, gluing and changes of the trivialisation.

## Main results

* `FurtherNotions.exists_section_over`: a section over the target of a bundle map comes from one over
  the source.
* `FurtherNotions.existsUnique_isometry_lineExtension`: the isometries between two extensions.
-/

open Bundle MulOpposite Set Function ChernSimons FurtherTheory FurtherTheory.BorderedField
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] [SimplyConnectedSpace G]

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] [SimplyConnectedSpace G] in
/-- A section that is the given one over the boundary, with the constant extension of its
quotient. -/
theorem exists_section_boundary_one (W : BorderedField I G) {f : W.carrier → W.bundle.E}
    (hf : ContMDiff W.IY W.IQ ∞ f) (hfp : ∀ y, W.bundle.proj (f y) = y)
    (hfi : ∀ x, f (W.incl x) = W.boundarySection x) :
    ∃ (q : Section W) (Γ : q.Extension), q.toFun = f ∧ Γ.1 = fun _ => 1 :=
  ⟨⟨f, hf, hfp, fun _ => 1, fun x => by rw [hfi, op_one, one_smul]⟩,
    ⟨fun _ => 1, contMDiff_const, rfl⟩, rfl, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- A section over the target of a bundle map that takes the boundary section of the source to its
values comes from a section over the source. -/
theorem exists_section_over {W' W : BorderedField I G} {φ : W'.carrier → W.carrier}
    (hφ : ContMDiff W'.IY W.IY ∞ φ) {ψ : W'.bundle.E → W.bundle.E}
    (hψ : ψ ∈ PrincipalBundle.connectionMaps W.connection W'.connection)
    (hp : ∀ p, W.bundle.proj (ψ p) = φ (W'.bundle.proj p)) {f : W.carrier → W.bundle.E}
    (hf : ContMDiff W.IY W.IQ ∞ f) (hfp : ∀ y, W.bundle.proj (f y) = y)
    (hfi : ∀ x, f (φ (W'.incl x)) = ψ (W'.boundarySection x)) :
    ∃ (q' : Section W') (Γ' : q'.Extension), f ∘ φ = ψ ∘ q' ∧ Γ'.1 = fun _ => 1 := by
  obtain ⟨f', hf', hfp', hfi'⟩ := exists_section_eq_boundarySection W'
  choose g hg using fun y => W.bundle.exists_smul_eq
    (((hp (f' y)).trans (congrArg φ (hfp' y))).trans (hfp (φ y)).symm)
  have hgs : ContMDiff W'.IY I ∞ g :=
    W.isSmooth.contMDiff_of_smul_eq (hψ.1.comp hf') (hf.comp hφ) hg
  have h1 : ∀ x, g (W'.incl x) = 1 := fun x => W.bundle.eq_one_of_smul_eq
    (p := ψ (W'.boundarySection x)) (by
      have h := hg (W'.incl x)
      rwa [hfi', hfi] at h)
  refine ⟨⟨fun y => op (g y) • f' y, W'.isSmooth.contMDiff_smul.comp (hf'.prodMk hgs),
    fun y => (W'.bundle.proj_smul _ _).trans (hfp' y), fun _ => 1, fun x => by rw [h1, hfi']⟩,
    ⟨fun _ => 1, contMDiff_const, rfl⟩, funext fun y => ?_, rfl⟩
  exact (hg y).symm.trans (hψ.2.1 _ _).symm

variable [T2Space G] [CompactSpace G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}

/-- **Uniqueness of the extension.** For a simply connected group two extensions of the
Chern–Simons lines are joined by exactly one family of isometries that keeps the invariant sections,
and it is compatible with isomorphisms of fields, the lines of closed surfaces, the empty surface,
disjoint unions, reversal, gluing and changes of the trivialisation. -/
theorem existsUnique_isometry_lineExtension (L L' : LineExtension D) :
    ∃! Φ : ∀ W : BorderedField I G, L.Line W ≃ₗᵢ[ℂ] L'.Line W,
      (∀ W x, L'.invariant W (Φ W x) = L.invariant W x) ∧
      (∀ {W' W : BorderedField I G} (h : W'.Iso W) x, Φ W (L.map h x) = L'.map h (Φ W' x)) ∧
      (∀ (S : SurfaceField I G) x, L'.closed S (Φ S.toBordered x) = L.closed S x) ∧
      (∀ (W : BorderedField I G) [IsEmpty W.carrier] x, L'.unit W (Φ W x) = L.unit W x) ∧
      (∀ {W₁ W₂ W : BorderedField I G} (u : DisjointUnion W₁ W₂ W) a b,
        Φ W (L.product u a b) = L'.product u (Φ W₁ a) (Φ W₂ b)) ∧
      (∀ (W : BorderedField I G) x, Φ W (L.reversal W x) = L'.reversal W (Φ W.reverse x)) ∧
      (∀ {W : BorderedField I G} (C : W.Cut) x,
        Φ C.cut (L.gluing C x) = L'.gluing C (Φ W x)) ∧
      ∀ (W : BorderedField I G) (η : W.bundle.connections I W.IQ W.isSmooth)
        (r r' : BoundarySection W) (δ : W.circles.carrier → G)
        (h : ∀ x, r.1 x = op (δ x) • r'.1 x) κ x,
        Φ (withData W η r') (L.change W η r r' δ h κ x) =
          L'.change W η r r' δ h κ (Φ (withData W η r) x) := by
  let Φ : ∀ W : BorderedField I G, L.Line W ≃ₗᵢ[ℂ] L'.Line W := fun W =>
    (L.invariant W).trans (L'.invariant W).symm
  have hΦ : ∀ W x, L'.invariant W (Φ W x) = L.invariant W x := fun W x =>
    (L'.invariant W).apply_symm_apply _
  -- vectors with one common value are equal
  have hext : ∀ {W : BorderedField I G} {x y : L'.Line W} {q : Section W} (Γ : q.Extension),
      (L'.invariant W x).value q Γ = (L'.invariant W y).value q Γ → x = y := fun Γ h =>
    (L'.invariant _).injective (UniversalData.invariantLine_ext Γ h)
  have hmap : ∀ {W' W : BorderedField I G} (h : W'.Iso W) x,
      Φ W (L.map h x) = L'.map h (Φ W' x) := fun {W' W} h x => by
    obtain ⟨f, hf, hfp, hfi⟩ := exists_section_eq_boundarySection W
    obtain ⟨q, Γ, rfl, hΓ⟩ := exists_section_boundary_one W hf hfp hfi
    obtain ⟨q', Γ', hq, hΓ'⟩ := exists_section_over h.base.contMDiff h.mem_connectionMaps h.proj_map
      hf hfp fun x => by
        obtain ⟨y, hy, hyr⟩ := h.toHom.map_boundarySection x
        exact ((congrArg q hy).symm.trans (hfi y)).trans hyr
    have e : Γ.1 ∘ h.base = Γ'.1 := by rw [hΓ, hΓ']; rfl
    refine hext Γ ?_
    rw [hΦ, L.invariant_map h x q' q Γ' Γ hq e, L'.invariant_map h _ q' q Γ' Γ hq e, hΦ]
  have hprod : ∀ {W₁ W₂ W : BorderedField I G} (u : DisjointUnion W₁ W₂ W) a b,
      Φ W (L.product u a b) = L'.product u (Φ W₁ a) (Φ W₂ b) := fun {W₁ W₂ W} u a b => by
    obtain ⟨f, hf, hfp, hfi⟩ := exists_section_eq_boundarySection W
    obtain ⟨q, Γ, rfl, hΓ⟩ := exists_section_boundary_one W hf hfp hfi
    have hsec : ∀ {V : BorderedField I G} (h : V.Hom W), ∃ (q' : Section V) (Γ' : q'.Extension),
        q ∘ h.base = h.map ∘ q' ∧ Γ'.1 = fun _ => 1 := fun h =>
      exists_section_over h.contMDiff_base h.mem_connectionMaps h.proj_map hf hfp fun x => by
        obtain ⟨y, hy, hyr⟩ := h.map_boundarySection x
        exact ((congrArg q hy).symm.trans (hfi y)).trans hyr
    obtain ⟨q₁, Γ₁, hq₁, hΓ₁⟩ := hsec u.homLeft
    obtain ⟨q₂, Γ₂, hq₂, hΓ₂⟩ := hsec u.homRight
    have e₁ : ∀ y, Γ.1 (u.left y) = Γ₁.1 y := fun y => by rw [hΓ, hΓ₁]
    have e₂ : ∀ y, Γ.1 (u.right y) = Γ₂.1 y := fun y => by rw [hΓ, hΓ₂]
    refine hext Γ ?_
    rw [hΦ, L.invariant_product u a b q₁ q₂ q Γ₁ Γ₂ Γ (congrFun hq₁) (congrFun hq₂) e₁ e₂,
      L'.invariant_product u _ _ q₁ q₂ q Γ₁ Γ₂ Γ (congrFun hq₁) (congrFun hq₂) e₁ e₂, hΦ, hΦ]
  refine ⟨Φ, ⟨hΦ, hmap, fun S x => ?_, fun W _ x => ?_, hprod, fun W x => ?_, fun {W} C x => ?_,
    fun W η r r' δ h κ x => ?_⟩, fun Ψ hΨ => funext fun W => LinearIsometryEquiv.ext fun x =>
      (L'.invariant W).injective ((hΨ.1 W x).trans (hΦ W x).symm)⟩
  · obtain ⟨f, hf, hfp, hfi⟩ := exists_section_eq_boundarySection S.toBordered
    obtain ⟨q, Γ, rfl, hΓ⟩ := exists_section_boundary_one S.toBordered hf hfp hfi
    obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D S
    obtain ⟨c, hc⟩ := D.exists_chainBoundary_eq_two
      (c := Manifold.pushChain (F.2.1.comp q.contMDiff_toFun) 2 y.chain) (by
        rw [Manifold.chainBoundary_pushChain, y.chainBoundary_eq_zero, map_zero])
    have h := L'.invariant_closed S (Φ S.toBordered x) q Γ F y c hΓ hc
    rw [hΦ, L.invariant_closed S x q Γ F y c hΓ hc] at h
    exact (lineOf_ext_apply (mul_left_cancel₀ (Circle.coe_ne_zero _) h)).symm
  · let e : W.Iso W := CategoryTheory.CategoryStruct.id W
    have hu : ChernSimons.BorderedField.IsUnion e.toHom e.toHom :=
      ⟨isCompl_iff.2 ⟨disjoint_left.2 fun y => isEmptyElim y, codisjoint_iff.2
        (ext fun y => isEmptyElim y)⟩, by rw [union_self, e.image_boundarySection]⟩
    have : Nontrivial (L.Line W) := Module.nontrivial_of_finrank_eq_succ (L.finrank_eq_one W)
    obtain ⟨a, ha⟩ := exists_ne (0 : L.Line W)
    have h := hprod (DisjointUnion.ofIsUnion hu) a x
    rw [L.product_unit _ e rfl, L'.product_unit _ e rfl, map_smul, hmap] at h
    exact (smul_left_injective ℂ (fun h0 => ha ((Φ W).map_eq_zero_iff.1
      ((L'.map e).map_eq_zero_iff.1 h0))) h).symm
  · obtain ⟨f, hf, hfp, hfi⟩ := exists_section_eq_boundarySection W
    obtain ⟨q, Γ, rfl, hΓ⟩ := exists_section_boundary_one W hf hfp hfi
    obtain ⟨q', Γ', hq, hΓ'⟩ := exists_section_boundary_one W.reverse hf hfp hfi
    refine hext Γ ?_
    rw [hΦ, L.invariant_reversal W x q' q Γ' Γ hq.symm (hΓ.trans hΓ'.symm),
      L'.invariant_reversal W _ q' q Γ' Γ hq.symm (hΓ.trans hΓ'.symm), hΦ]
  · obtain ⟨f, hf, hfp, hfi, hfc⟩ := exists_section_eq_curveSection C
    obtain ⟨q, Γ, rfl, hΓ⟩ := exists_section_boundary_one W hf hfp hfi
    obtain ⟨q', Γ', hq, hΓ'⟩ := exists_section_over C.isCutAlong.2.2.2.2.2.1.1 C.glueMap_mem
      C.proj_glueMap hf hfp fun x => by
        have hx : W.bundle.proj (C.glueMap (C.cut.boundarySection x)) = C.glue (C.cut.incl x) := by
          rw [C.proj_glueMap, C.cut.proj_boundarySection]
        rcases C.glueMap_boundarySection (mem_range_self x) with ⟨y, hy⟩ | ⟨y, hy⟩
        · rw [← hx, ← hy, W.proj_boundarySection]
          exact hfi y
        · rw [← hx, ← hy, C.proj_curveSection]
          exact hfc y
    have e : Γ.1 ∘ C.glue = Γ'.1 := by rw [hΓ, hΓ']; rfl
    refine hext Γ' ?_
    rw [hΦ, L.invariant_gluing C x q' q Γ' Γ hq e, L'.invariant_gluing C _ q' q Γ' Γ hq e, hΦ]
  · obtain ⟨f, hf, hfp, hfi⟩ := exists_section_eq_boundarySection (withData W η r)
    obtain ⟨g, hg, hgδ⟩ := UniversalData.exists_extension_quotient h
    let q : Section (withData W η r) := ⟨f, hf, hfp, fun _ => 1, fun x => by
      rw [hfi, op_one, one_smul]⟩
    let q' : Section (withData W η r') := ⟨f, hf, hfp, δ, fun x => (hfi x).trans (h x)⟩
    let Γ : q.Extension := ⟨fun _ => 1, contMDiff_const, rfl⟩
    let Γ' : q'.Extension := ⟨g, hg, hgδ⟩
    obtain ⟨i⟩ := W.nonempty_index
    have e₁ := (L.invariant_change W η r r' δ h κ x q q' rfl).2 ⟨g, hg, hgδ⟩ Γ Γ' i.surface
      (mul_one _).symm
    have e₂ := (L'.invariant_change W η r r' δ h κ (Φ _ x) q q' rfl).2 ⟨g, hg, hgδ⟩ Γ Γ' i.surface
      (mul_one _).symm
    refine hext Γ' ?_
    rw [hΦ]
    rw [hΦ] at e₂
    exact e₁.trans e₂.symm

end FurtherNotions
