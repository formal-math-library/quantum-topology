/-
The Chern–Simons lines extend to bordered fields.
-/
import Canon.ChernSimons.Classical.LineExtension
import Canon.Lemmas.ComplementaryLemmas.ChernSimons.SurfaceUnion
import Canon.Lemmas.FurtherTheory.ChernSimons.BorderedUnion
import Canon.Lemmas.FurtherTheory.ChernSimons.GeneratorRatios
import Canon.Lemmas.FurtherTheory.ChernSimons.LineFamily
import Canon.Lemmas.FurtherTheory.ChernSimons.TotalSpace

/-!
# Existence of extensions of the Chern–Simons lines

The lines are copies of `ℂ`, and every structure map multiplies by the ratio of generators at
corresponding points. The laws are identities of these ratios at points that correspond along all
the maps of a law.

## Main results

* `ChernSimons.UniversalData.exists_lineExtension`
* `ChernSimons.UniversalData.nonempty_lineExtension`
-/

open Bundle MulOpposite Manifold FurtherTheory.BorderedField
open scoped Manifold ContDiff ComplexConjugate

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.UniversalData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4}

/-- The Chern–Simons lines of universal data extend to bordered fields, and the isometries of gluing
are natural in all maps of the fields that lift to the cut fields. -/
theorem exists_lineExtension (D : UniversalData I G ξ lam) :
    ∃ L : LineExtension D, ∀ {W' W : BorderedField I G} (g : W'.Iso W) (C' : W'.Cut) (C : W.Cut)
      (gc : C'.cut.Iso C.cut), C.glueMap ∘ gc.map = g.map ∘ C'.glueMap → ∀ x : L.Line W',
        L.gluing C (L.map g x) = L.map gc (L.gluing C' x) := by
  obtain ⟨β, hβ⟩ := D.exists_potential fun c hc => D.cochain_pushChain_proj_eq_chernSimonsForm hc
  have hβ' : D.IsPotential β := hβ
  choose u hu using D.exists_generator hβ'
  have hu' : D.IsGenerating β u := hu
  choose r hr using fun (W' W : BorderedField I G) (h : W'.Hom W) => exists_map_scalar hu' h
  choose p hp using fun (W₁ W₂ W : BorderedField I G) (h₁ : W₁.Hom W) (h₂ : W₂.Hom W) =>
    exists_product_scalar hu' h₁ h₂
  choose ρ hρ using fun W : BorderedField I G => exists_reversal_scalar hu' W
  choose q hq using fun (W : BorderedField I G) (C : W.Cut) => exists_gluing_scalar hu' hβ' C
  choose e he using fun S : SurfaceField I G => exists_closed_equiv hu' S
  choose inv hinv using fun (_ : SimplyConnectedSpace G) (W : BorderedField I G) =>
    exists_invariantLine_equiv (W := W) hβ' (hu' W)
  choose m hm hm' using fun (_ : SimplyConnectedSpace G) (W : BorderedField I G)
    (η : W.bundle.connections I W.IQ W.isSmooth) (r r' : BoundarySection W)
    (δ : W.circles.carrier → G) (h : ∀ x, r.1 x = op (δ x) • r'.1 x) => exists_change D (η := η) h
  let pt : ∀ W : BorderedField I G, D.Point W := fun W => Classical.choice (D.nonempty_point W)
  have hcancel : ∀ a b c : Circle, c⁻¹ * a⁻¹ = b * (a * b * c)⁻¹ := fun a b c => by
    rw [mul_inv_rev, mul_inv_rev, mul_left_comm b, mul_inv_cancel_left]
  have hmul : ∀ (a b : ℂ) (s s₁ s₂ t : Circle), s₁ * s₂ = t * s →
      (t : ℂ) * (a * b) * s = a * s₁ * (b * s₂) := fun a b s s₁ s₂ t h => by
    have h' := congrArg (Subtype.val : Circle → ℂ) h
    simp only [Circle.coe_mul] at h'
    linear_combination -(a * b) * h'
  have hconj : ∀ (x : ℂ) (s s' t w : Circle), s' * s = w →
      ((w⁻¹ : Circle) : ℂ) * conj ((t : ℂ) * x) * s = conj (x * (t * s' : Circle)) :=
    fun x s s' t w h => by
      have h' : ((w⁻¹ : Circle) : ℂ) * s = conj (s' : ℂ) := by
        rw [← h, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_rev, inv_mul_cancel_comm]
      rw [Circle.coe_mul, map_mul, map_mul, map_mul]
      linear_combination conj x * conj (t : ℂ) * h'
  have hphase : ∀ (x : ℂ) (s : Circle) (t t' : AddCircle (1 : ℝ)),
      (AddCircle.toCircle t : ℂ) * (x * (s * AddCircle.toCircle (-(t - t')) : Circle)) =
        (AddCircle.toCircle t' : ℂ) * (x * s) := fun x s t t' => by
    have h := congrArg (Subtype.val : Circle → ℂ)
      ((AddCircle.toCircle_add t (-(t - t'))).symm.trans (congrArg _ (by abel : _ = t')))
    rw [Circle.coe_mul] at h
    rw [Circle.coe_mul]
    linear_combination x * s * h
  -- points of an empty field are equal
  have hsub : ∀ (W : BorderedField I G) [IsEmpty W.carrier] (a b : D.Point W), a = b :=
    fun W _ a b => by
      have : IsEmpty W.bundle.E := Function.isEmpty W.bundle.proj
      have : IsEmpty W.circles.carrier := Function.isEmpty W.incl
      obtain ⟨F, ⟨ya, za, _⟩⟩ := a
      obtain ⟨F', ⟨yb, zb, _⟩⟩ := b
      obtain rfl : F = F' := Subtype.ext (funext fun x => isEmptyElim x)
      obtain rfl : ya = yb := SmoothFundamentalCycle.chain_injective
        ((smoothChain_eq_zero _).trans (smoothChain_eq_zero _).symm)
      obtain rfl : za = zb := SmoothFundamentalCycle.chain_injective
        ((smoothChain_eq_zero _).trans (smoothChain_eq_zero _).symm)
      rfl
  -- the ratios of gluing are natural
  have hnat : ∀ {W' W : BorderedField I G} (g : W'.Iso W) (C' : W'.Cut) (C : W.Cut)
      (gc : C'.cut.Iso C.cut), C.glueMap ∘ gc.map = g.map ∘ C'.glueMap → ∀ x : ℂ,
        (q W C : ℂ) * (r W' W g.toHom * x) = r _ _ gc.toHom * (q W' C' * x) := by
    intro W' W g C' C gc hglue x
    let F := (pt W).1
    obtain ⟨ic', i', hG⟩ := exists_isGlued C' (restrictMap g.mem_connectionMaps F)
    obtain ⟨i, hg⟩ := exists_isImage g F i'
    obtain ⟨ic, hgc⟩ := exists_isImage gc (restrictMap C.glueMap_mem F) ic'
    have f : restrictMap gc.mem_connectionMaps (restrictMap C.glueMap_mem F) =
        restrictMap C'.glueMap_mem (restrictMap g.mem_connectionMaps F) :=
      Subtype.ext (congrArg (F.1 ∘ ·) hglue)
    rw [f] at hgc
    have h1 := hq _ _ _ _ hG
    rw [hr _ _ _ _ _ hgc, hr _ _ _ _ _ hg,
      hq _ _ _ _ (hG.map (gc := gc.toHom) hglue hg hgc rfl), ← mul_assoc, ← mul_assoc] at h1
    have h2 := congrArg (Subtype.val : Circle → ℂ) (mul_right_cancel (G := Circle) h1)
    simp only [Circle.coe_mul] at h2
    linear_combination x * h2
  refine ⟨{
    Line := fun _ => ℂ
    map := fun {W' W} h => (r W' W h.toHom).scalarIsometry
    map_id := fun {W} h hid x => ?_
    map_comp := fun {W'' W' W} g h k hk x => ?_
    finrank_eq_one := fun _ => Module.finrank_self ℂ
    closed := e
    norm_closed := fun S x F y => ?_
    closed_map := fun {S' S} h Ψ hΨ x => ?_
    unit := fun W _ => (u W (pt W)).scalarIsometry
    unit_map := fun {W' W} _ _ h x => ?_
    product := fun {W₁ W₂ W} v => (p W₁ W₂ W v.homLeft v.homRight : ℂ) • LinearMap.mul ℂ ℂ
    norm_product := fun {W₁ W₂ W} v a b => ?_
    product_map := fun {W₁ W₂ W W₁' W₂' W'} v v' g g₁ g₂ e₁ e₂ a b => ?_
    product_assoc := fun {W₁ W₂ W₃ W₁₂ W₂₃ W} vi vl vj vr e₁ e₂ e₃ a b c => ?_
    product_comm := fun {W₁ W₂ W} v v' e₁ e₂ a b => ?_
    product_unit := fun {W₁ W₂ W} _ v g hg a b => ?_
    closed_product := fun {S₁ S₂ S} h₁ h₂ v e₁ e₂ => ?_
    reversal := fun W => (ρ W)⁻¹.conjIsometry
    reversal_map := fun {W' W} h x => ?_
    reversal_unit := fun W _ _ x => ?_
    reversal_product := fun {W₁ W₂ W} v v' e₁ e₂ a b => ?_
    closed_reversal := fun S => ?_
    gluing := fun {W} C => (q W C).scalarIsometry
    gluing_map := fun g C' C gc _ _ _ => hnat g C' C gc
    gluing_unit := fun {W} _ C _ x => ?_
    gluing_product := fun {W₁ W₂ W} v C₁ C₂ C w e₁ e₂ a b => ?_
    gluing_reversal := fun {W} C x => ?_
    invariant := fun {sc} W => inv sc W
    invariant_map := fun {sc W' W} h x q' q Γ' Γ eq eΓ => ?_
    invariant_product := fun {sc W₁ W₂ W} v a b q₁ q₂ q Γ₁ Γ₂ Γ eq₁ eq₂ eΓ₁ eΓ₂ => ?_
    invariant_reversal := fun {sc} W x q' q Γ' Γ eq eΓ => ?_
    invariant_gluing := fun {sc W} C x s' s Γ' Γ eq eΓ => ?_
    invariant_closed := fun {sc} S x s Γ F y c hΓ hc => ?_
    change := fun {sc} W η r r' δ h => ((m sc W η r r' δ h).compl₂
      (inv sc (withData W η r)).toLinearEquiv.toLinearMap).compr₂
        (inv sc (withData W η r')).symm.toLinearEquiv.toLinearMap
    norm_change := fun {sc} W η r r' δ h κ x => ?_
    invariant_change := fun {sc} W η r r' δ h κ x q q' eq => ?_
    change_change := fun {sc} W η r r' r'' δ δ' δ'' h h' h'' κ κ' κ'' x hκ => ?_
    smooth := fun {sc} W {V} _ _ _ η r h => ?_ }, hnat⟩
  · show (r W W h.toHom : ℂ) * x = x
    rw [show r W W h.toHom = 1 from mul_eq_right.1 (hr W W h.toHom _ _
      (isImage_self (h := h.toHom) hid (pt W))).symm, Circle.coe_one, one_mul]
  · show (r W'' W k.toHom : ℂ) * x = r W' W g.toHom * (r W'' W' h.toHom * x)
    let F := (pt W).1
    obtain ⟨i''⟩ := W''.nonempty_index
    obtain ⟨i', hi'⟩ := exists_isImage h (restrictMap g.mem_connectionMaps F) i''
    obtain ⟨i, hi⟩ := exists_isImage g F i'
    have h1 := hr _ _ _ _ _ hi'
    rw [hr _ _ _ _ _ hi, hr _ _ k.toHom _ _ (hi'.trans (k := k.toHom) hk hi), ← mul_assoc] at h1
    rw [mul_right_cancel h1, Circle.coe_mul]
    ring
  · obtain ⟨i⟩ : Nonempty {i : S.toBordered.Index // i.surface.chain = y.chain} := by
      obtain ⟨z⟩ := SmoothFundamentalCycle.nonempty_curve S.toBordered.circles.orientation
      exact ⟨⟨⟨y, z, by rw [y.chainBoundary_eq_zero, smoothChain_eq_zero z.chain, map_zero]⟩, rfl⟩⟩
    rw [he S x F y i.1 i.2, norm_mul, Circle.norm_coe, mul_one]
  · refine Subtype.ext (funext fun F => funext fun y => ?_)
    obtain ⟨y', -, hy⟩ := y.exists_eq_push h.base h.preserves
    obtain ⟨z'⟩ := SmoothFundamentalCycle.nonempty_curve S'.toBordered.circles.orientation
    let i' : S'.toBordered.Index :=
      ⟨y', z', by rw [y'.chainBoundary_eq_zero, smoothChain_eq_zero z'.chain, map_zero]⟩
    obtain ⟨i, hi⟩ := exists_isImage h.toBordered F i'
    rw [hΨ.apply_eq h.mem_connectionMaps _ F hy,
      he S' x _ y' i' rfl,
      he S _ F y i (hi.2.1.trans hy.symm)]
    refine Eq.trans ?_ (congrArg (fun c : Circle => x * (c : ℂ)) (hr _ _ _ _ _ hi)).symm
    show (r _ _ _ : ℂ) * x * _ = _
    rw [Circle.coe_mul]
    ring
  · show (u W (pt W) : ℂ) * (r W' W h.toHom * x) = u W' (pt W') * x
    obtain ⟨i, hi⟩ := exists_isImage h (pt W).1 (pt W').2
    rw [hsub W' (pt W') _, hr _ _ _ _ _ hi, hsub W (pt W) ((pt W).1, i), Circle.coe_mul]
    ring
  · show ‖(p W₁ W₂ W v.homLeft v.homRight : ℂ) * (a * b)‖ = _
    simp [Circle.norm_coe]
  · let h₁ := v.homLeft
    let h₂ := v.homRight
    let h₁' := v'.homLeft
    let h₂' := v'.homRight
    have hu₂ := v'.isUnion
    show (p W₁ W₂ W h₁ h₂ : ℂ) * (r W₁' W₁ g₁.toHom * a * (r W₂' W₂ g₂.toHom * b)) =
      r W' W g.toHom * (p W₁' W₂' W' h₁' h₂' * (a * b))
    let F := (pt W).1
    let F' := restrictMap g.mem_connectionMaps F
    obtain ⟨i', hi'⟩ := exists_isJoin hu₂ F' (pt W₁').2 (pt W₂').2
    obtain ⟨i, hg⟩ := exists_isImage g F i'
    obtain ⟨i₁, hg₁⟩ := exists_isImage g₁ (restrictMap h₁.mem_connectionMaps F) (pt W₁').2
    obtain ⟨i₂, hg₂⟩ := exists_isImage g₂ (restrictMap h₂.mem_connectionMaps F) (pt W₂').2
    have f₁ : restrictMap g₁.mem_connectionMaps (restrictMap h₁.mem_connectionMaps F) =
        restrictMap h₁'.mem_connectionMaps F' :=
      Subtype.ext (congrArg (F.1 ∘ ·) e₁).symm
    have f₂ : restrictMap g₂.mem_connectionMaps (restrictMap h₂.mem_connectionMaps F) =
        restrictMap h₂'.mem_connectionMaps F' :=
      Subtype.ext (congrArg (F.1 ∘ ·) e₂).symm
    rw [f₁] at hg₁
    rw [f₂] at hg₂
    have h1 := hp _ _ _ _ _ _ _ _ hi'
    rw [hr _ _ _ _ _ hg₁, hr _ _ _ _ _ hg₂, hr _ _ _ _ _ hg, mul_mul_mul_comm,
      hp _ _ _ _ _ _ _ _ (hi'.map (g := g.toHom) e₁ e₂ hg hg₁ hg₂ rfl rfl), ← mul_assoc,
      ← mul_assoc] at h1
    have h2 : ((r W₁' W₁ g₁.toHom * r W₂' W₂ g₂.toHom * p W₁ W₂ W h₁ h₂ : Circle) : ℂ) =
        (p W₁' W₂' W' h₁' h₂' * r W' W g.toHom : Circle) :=
      congrArg Subtype.val (mul_right_cancel (G := Circle) h1)
    simp only [Circle.coe_mul] at h2
    linear_combination a * b * h2
  · let i₁ := vi.homLeft
    let i₂ := vi.homRight
    let j₂ := vj.homLeft
    let j₃ := vj.homRight
    let h₁₂ := vl.homLeft
    let h₃ := vl.homRight
    let h₁ := vr.homLeft
    let h₂₃ := vr.homRight
    have hi := vi.isUnion
    have hj := vj.isUnion
    have hl := vl.isUnion
    have e₁ : h₁.map = h₁₂.map ∘ i₁.map := e₁
    have e₂ : h₂₃.map ∘ j₂.map = h₁₂.map ∘ i₂.map := e₂
    have e₃ : h₂₃.map ∘ j₃.map = h₃.map := e₃
    show (p W₁₂ W₃ W h₁₂ h₃ : ℂ) * (p W₁ W₂ W₁₂ i₁ i₂ * (a * b) * c) =
      p W₁ W₂₃ W h₁ h₂₃ * (a * (p W₂ W₃ W₂₃ j₂ j₃ * (b * c)))
    let F := (pt W).1
    obtain ⟨i₁₂, hi₁₂⟩ := exists_isJoin hi (restrictMap h₁₂.mem_connectionMaps F) (pt W₁).2
      (pt W₂).2
    obtain ⟨i, hl'⟩ := exists_isJoin hl F i₁₂ (pt W₃).2
    obtain ⟨i₂₃, hj'⟩ := exists_isJoin hj (restrictMap h₂₃.mem_connectionMaps F) (pt W₂).2 (pt W₃).2
    have f₂ : restrictMap j₂.mem_connectionMaps (restrictMap h₂₃.mem_connectionMaps F) =
        restrictMap i₂.mem_connectionMaps (restrictMap h₁₂.mem_connectionMaps F) :=
      Subtype.ext (congrArg (F.1 ∘ ·) e₂)
    have f₃ : restrictMap j₃.mem_connectionMaps (restrictMap h₂₃.mem_connectionMaps F) =
        restrictMap h₃.mem_connectionMaps F :=
      Subtype.ext (congrArg (F.1 ∘ ·) e₃)
    rw [f₂, f₃] at hj'
    have h1 := hp _ _ _ _ _ _ _ _ hi₁₂
    have h2 := hp _ _ _ _ _ _ _ _ hl'
    have h3 := hp _ _ _ _ _ _ _ _ hj'
    have h4 := hp _ _ _ _ _ _ _ _ (hl'.assoc e₁ e₂ e₃ hi₁₂ hj'
      (congrArg (F.1 ∘ ·) e₁).symm rfl)
    have h5 : ((p W₁₂ W₃ W h₁₂ h₃ * p W₁ W₂ W₁₂ i₁ i₂ : Circle) : ℂ) =
        (p W₁ W₂₃ W h₁ h₂₃ * p W₂ W₃ W₂₃ j₂ j₃ : Circle) := by
      refine congrArg Subtype.val (mul_right_cancel (G := Circle) (b := u W (F, i)) ?_)
      rw [mul_comm (p W₁₂ W₃ W h₁₂ h₃), mul_assoc, ← h2, ← mul_assoc, ← h1, mul_assoc, h3,
        mul_left_comm, h4, mul_left_comm, ← mul_assoc]
    simp only [Circle.coe_mul] at h5
    linear_combination a * b * c * h5
  · let h₁ := v.homLeft
    let h₂ := v.homRight
    obtain rfl : v' = v.swap := FurtherTheory.BorderedField.DisjointUnion.eq_of_map_eq e₁ e₂
    show (p W₁ W₂ W h₁ h₂ : ℂ) * (a * b) = p W₂ W₁ W h₂ h₁ * (b * a)
    obtain ⟨i, hi⟩ := exists_isJoin v.isUnion (pt W).1 (pt W₁).2 (pt W₂).2
    have h1 := hp _ _ _ _ _ _ _ _ hi
    rw [mul_comm, hp _ _ _ _ _ _ _ _ hi.symm] at h1
    rw [mul_right_cancel h1, mul_comm a b]
  · let h₁ := v.homLeft
    let h₂ := v.homRight
    show (p W₁ W₂ W h₁ h₂ : ℂ) * (a * b) =
      (u W₂ (pt W₂) * b : ℂ) * (r W₁ W g.toHom * a)
    obtain ⟨i, hi⟩ := exists_isJoin v.isUnion (pt W).1 (pt W₁).2 (pt W₂).2
    have h1 := hp _ _ _ _ _ _ _ _ hi
    rw [hr _ _ _ _ _ (hi.isImage (g := g.toHom) hg), mul_right_comm,
      hsub W₂ (_, (pt W₂).2) (pt W₂)] at h1
    rw [← mul_right_cancel h1, Circle.coe_mul]
    ring
  · refine ComplementaryLemmas.SurfaceUnion.isUnionProduct_of_forall v e₁ e₂ fun μ hμ a b => ?_
    obtain ⟨i₁⟩ := S₁.toBordered.nonempty_index
    obtain ⟨i₂⟩ := S₂.toBordered.nonempty_index
    let F : PrincipalBundle.connectionMaps D.connection S.connection := (pt S.toBordered).1
    obtain ⟨i, hi⟩ := exists_isJoin v.isUnion F i₁ i₂
    have hy : i.surface.chain = pushChain h₁.contMDiff_base 2 i₁.surface.chain +
        pushChain h₂.contMDiff_base 2 i₂.surface.chain :=
      hi.2.2.1.trans (congrArg₂ (· + ·)
        (pushChain_congr _ _ (BorderedField.base_congr (W' := S₁.toBordered) (W := S.toBordered)
          v.homLeft.proj_map h₁.proj_map e₁) 2 _)
        (pushChain_congr _ _ (BorderedField.base_congr (W' := S₂.toBordered) (W := S.toBordered)
          v.homRight.proj_map h₂.proj_map e₂) 2 _))
    refine lineOf_ext_apply (F := F) (y := i.surface) ?_
    rw [he S _ F i.surface i rfl, hμ.2 _ _ F (restrictMap v.mapLeft_mem F)
      (restrictMap v.mapRight_mem F) i.surface i₁.surface i₂.surface
      (congrArg (F.1 ∘ ·) e₁) (congrArg (F.1 ∘ ·) e₂) hy, he S₁ a _ _ i₁ rfl, he S₂ b _ _ i₂ rfl]
    exact hmul _ _ _ _ _ _ (hp _ _ _ _ _ _ _ _ hi)
  · show ((ρ W)⁻¹ : Circle) * conj ((r W'.reverse W.reverse h.reverse.toHom : ℂ) * x) =
      r W' W h.toHom * (((ρ W')⁻¹ : Circle) * conj x)
    obtain ⟨i, hi⟩ := exists_isImage h (pt W).1 (pt W').2
    have hrev : D.IsImage h.reverse.toHom (Point.neg D _) (Point.neg D _) := hi.neg
    have h1 : ρ W' = r W'.reverse W.reverse h.reverse.toHom * r W' W h.toHom * ρ W := by
      rw [← hρ W' (restrictMap h.mem_connectionMaps (pt W).1, (pt W').2), ← hρ W ((pt W).1, i),
        hr _ _ _ _ _ hi, hr _ _ _ _ _ hrev, mul_mul_mul_comm]
    have h2 : ((ρ W)⁻¹ : Circle) * (r W'.reverse W.reverse h.reverse.toHom)⁻¹ =
        r W' W h.toHom * (ρ W')⁻¹ := by
      rw [h1]
      exact hcancel _ _ _
    have h3 := congrArg (Subtype.val : Circle → ℂ) h2
    simp only [Circle.coe_mul, Circle.coe_inv_eq_conj] at h3
    rw [map_mul, Circle.coe_inv_eq_conj, Circle.coe_inv_eq_conj]
    linear_combination conj x * h3
  · show (u W (pt W) : ℂ) * (((ρ W)⁻¹ : Circle) * conj x) =
      conj ((u W.reverse (pt W.reverse) : ℂ) * x)
    rw [hsub W.reverse (pt W.reverse) (Point.neg D (pt W)), ← hρ W (pt W), map_mul, ← mul_assoc,
      ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_rev, mul_inv_cancel_left]
  · let h₁ := v.homLeft
    let h₂ := v.homRight
    obtain rfl : v' = v.reverse := FurtherTheory.BorderedField.DisjointUnion.eq_of_map_eq e₁ e₂
    show ((ρ W)⁻¹ : Circle) * conj ((p _ _ _ h₁.reverse h₂.reverse : ℂ) * (a * b)) =
      p W₁ W₂ W h₁ h₂ * ((((ρ W₁)⁻¹ : Circle) * conj a) * (((ρ W₂)⁻¹ : Circle) * conj b))
    obtain ⟨i, hi⟩ := exists_isJoin v.isUnion (pt W).1 (pt W₁).2 (pt W₂).2
    have h1 : ρ W₁ * ρ W₂ = p _ _ _ h₁.reverse h₂.reverse * p W₁ W₂ W h₁ h₂ * ρ W := by
      rw [← hρ W₁ (restrictMap h₁.mem_connectionMaps (pt W).1, (pt W₁).2),
        ← hρ W₂ (restrictMap h₂.mem_connectionMaps (pt W).1, (pt W₂).2), ← hρ W ((pt W).1, i),
        mul_mul_mul_comm, hp _ _ _ _ _ _ _ _ hi, hp _ _ _ _ _ _ _ _ hi.neg, mul_mul_mul_comm]
    have h2 : ((ρ W)⁻¹ : Circle) * (p _ _ _ h₁.reverse h₂.reverse)⁻¹ =
        p W₁ W₂ W h₁ h₂ * (ρ W₁ * ρ W₂)⁻¹ := by
      rw [h1]
      exact hcancel _ _ _
    have h3 := congrArg (Subtype.val : Circle → ℂ) h2
    simp only [Circle.coe_mul, Circle.coe_inv_eq_conj, map_mul] at h3
    simp only [map_mul, Circle.coe_inv_eq_conj]
    linear_combination conj a * conj b * h3
  · refine ComplementaryLemmas.SurfaceUnion.exists_isReversal fun h Φ hid hΦ x => ?_
    let a := pt S.toBordered
    obtain ⟨z⟩ := SmoothFundamentalCycle.nonempty_curve S.reverse.toBordered.circles.orientation
    let i : S.reverse.toBordered.Index := ⟨a.2.neg.surface, z, by
      rw [a.2.neg.surface.chainBoundary_eq_zero, smoothChain_eq_zero z.chain, map_zero]⟩
    have hi : D.IsImage h.toHom (a.1, i) (Point.neg D a) := by
      refine ⟨(congrArg (a.1.1 ∘ ·) hid).symm, (pushChain_eq_self _ (fun x => ?_) 2 _).symm, ?_⟩
      · exact BorderedField.base_congr (φ' := id) (ψ' := id) h.toHom.proj_map (fun _ => rfl) hid x
      · rw [smoothChain_eq_zero (Point.neg D a).2.boundary.chain, smoothChain_eq_zero z.chain,
          map_zero, map_zero]
    refine lineOf_ext_apply (F := a.1) (y := a.2.surface) ?_
    rw [he S _ a.1 a.2.surface a.2 rfl, hΦ _ a.1 a.2.surface i.surface rfl,
      he S.reverse x a.1 i.surface i rfl, hr _ _ _ _ _ hi]
    exact hconj _ _ _ _ _ (hρ S.toBordered a)
  · show (u C.cut (pt C.cut) : ℂ) * (q W C * x) = u W (pt W) * x
    obtain ⟨ic, i, hG⟩ := exists_isGlued C (pt W).1
    rw [hsub W (pt W) _, hq _ _ _ _ hG, hsub C.cut (pt C.cut) (_, ic), Circle.coe_mul]
    ring
  · let h₁ := v.homLeft
    let h₂ := v.homRight
    let k₁ := w.homLeft
    let k₂ := w.homRight
    show (q W C : ℂ) * (p W₁ W₂ W h₁ h₂ * (a * b)) =
      p C₁.cut C₂.cut C.cut k₁ k₂ * (q W₁ C₁ * a * (q W₂ C₂ * b))
    let F := (pt W).1
    obtain ⟨c₁, i₁, hG₁⟩ := exists_isGlued C₁ (restrictMap h₁.mem_connectionMaps F)
    obtain ⟨c₂, i₂, hG₂⟩ := exists_isGlued C₂ (restrictMap h₂.mem_connectionMaps F)
    obtain ⟨i, hi⟩ := exists_isJoin v.isUnion F i₁ i₂
    obtain ⟨ic, hic⟩ := exists_isJoin w.isUnion (restrictMap C.glueMap_mem F) c₁ c₂
    have f₁ : restrictMap k₁.mem_connectionMaps (restrictMap C.glueMap_mem F) =
        restrictMap C₁.glueMap_mem (restrictMap h₁.mem_connectionMaps F) :=
      Subtype.ext (congrArg (F.1 ∘ ·) e₁)
    have f₂ : restrictMap k₂.mem_connectionMaps (restrictMap C.glueMap_mem F) =
        restrictMap C₂.glueMap_mem (restrictMap h₂.mem_connectionMaps F) :=
      Subtype.ext (congrArg (F.1 ∘ ·) e₂)
    rw [f₁, f₂] at hic
    have h1 := hp _ _ _ _ _ _ _ _ hi
    rw [hq _ _ _ _ hG₁, hq _ _ _ _ hG₂, mul_mul_mul_comm, hp _ _ _ _ _ _ _ _ hic,
      hq _ _ _ _ (hG₁.join e₁ e₂ hG₂ hi hic rfl), ← mul_assoc, ← mul_assoc] at h1
    have h2 := congrArg (Subtype.val : Circle → ℂ) (mul_right_cancel (G := Circle) h1)
    simp only [Circle.coe_mul] at h2
    linear_combination -(a * b) * h2
  · show (q W C : ℂ) * (((ρ W)⁻¹ : Circle) * conj x) =
      ((ρ C.cut)⁻¹ : Circle) * conj ((q W.reverse C.reverse : ℂ) * x)
    obtain ⟨ic, i, hG⟩ := exists_isGlued C (pt W).1
    have h1 : ρ W = q W.reverse C.reverse * q W C * ρ C.cut := by
      rw [← hρ W ((pt W).1, i), ← hρ C.cut (restrictMap C.glueMap_mem (pt W).1, ic),
        hq _ _ _ _ hG, hq _ _ _ _ hG.neg, mul_mul_mul_comm]
    have h2 : q W C * (ρ W)⁻¹ = ((ρ C.cut)⁻¹ : Circle) * (q W.reverse C.reverse)⁻¹ := by
      rw [h1]
      exact (hcancel _ _ _).symm
    have h3 := congrArg (Subtype.val : Circle → ℂ) h2
    simp only [Circle.coe_mul, Circle.coe_inv_eq_conj] at h3
    simp only [map_mul, Circle.coe_inv_eq_conj]
    linear_combination conj x * h3
  · show (inv sc W ((r W' W h.toHom : ℂ) * x)).value q Γ = (inv sc W' x).value q' Γ'
    obtain ⟨i, hi⟩ := exists_isImage h (pt W).1 (pt W').2
    rw [hinv sc W _ q Γ ((pt W).1, i), hinv sc W' _ q' Γ' (restrictMap h.mem_connectionMaps
      (pt W).1, (pt W').2),
      hr _ _ _ _ _ hi, sectionPhase_image hi eq eΓ]
    simp only [Circle.coe_mul]
    ring
  · let h₁ := v.homLeft
    let h₂ := v.homRight
    show (inv sc W ((p W₁ W₂ W h₁ h₂ : ℂ) * (a * b))).value q Γ =
      (inv sc W₁ a).value q₁ Γ₁ * (inv sc W₂ b).value q₂ Γ₂
    obtain ⟨i, hi⟩ := exists_isJoin v.isUnion (pt W).1 (pt W₁).2 (pt W₂).2
    have h1 := congrArg (Subtype.val : Circle → ℂ) (hp _ _ _ _ _ _ _ _ hi)
    rw [hinv sc W _ q Γ _, hinv sc W₁ _ q₁ Γ₁ _, hinv sc W₂ _ q₂ Γ₂ _,
      ← sectionPhase_join hi (funext eq₁) (funext eq₂) (funext eΓ₁) (funext eΓ₂),
      AddCircle.toCircle_add]
    simp only [Circle.coe_mul] at h1 ⊢
    generalize (AddCircle.toCircle (sectionPhase β q₁ Γ₁ _) : ℂ) = z₁
    generalize (AddCircle.toCircle (sectionPhase β q₂ Γ₂ _) : ℂ) = z₂
    linear_combination -(a * b * z₁ * z₂) * h1
  · show (inv sc W (((ρ W)⁻¹ : Circle) * conj x)).value q Γ =
      conj ((inv sc W.reverse x).value q' Γ')
    rw [hinv sc W _ q Γ (pt W), hinv sc W.reverse _ q' Γ' (Point.neg D (pt W)),
      sectionPhase_neg eq eΓ, map_mul, ← Circle.coe_inv_eq_conj (_ * _), AddCircle.toCircle_neg,
      mul_inv, inv_inv, eq_inv_mul_iff_mul_eq.2 (hρ W (pt W))]
    have h1 : (((ρ W)⁻¹ : Circle) : ℂ) * ρ W = 1 := by
      rw [← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
    simp only [Circle.coe_mul]
    generalize (AddCircle.toCircle (sectionPhase β q Γ _) : ℂ) = z
    linear_combination conj x * ((u W.reverse (Point.neg D (pt W)))⁻¹ : Circle) * z * h1
  · show (inv sc C.cut ((q W C : ℂ) * x)).value s' Γ' = (inv sc W x).value s Γ
    obtain ⟨ic, i, hG⟩ := exists_isGlued C (pt W).1
    rw [hinv sc C.cut _ s' Γ' _, hinv sc W _ s Γ _, hq _ _ _ _ hG, sectionPhase_glued hG eq eΓ]
    simp only [Circle.coe_mul]
    ring
  · obtain ⟨i, rfl⟩ := exists_index_of_surface S.toBordered y
    have hs : sectionPhase β s Γ (F, i) = -β (chainBoundary 2 c) := by
      rw [sectionPhase, hΓ, hc]
      refine (congrArg₂ (fun (t : ℝ) b => (t : AddCircle (1 : ℝ)) - β b) ?_
        (pushChain_congr _ _ (fun y => congrArg F.1 ?_) 2 _)).trans (zero_sub _)
      · exact (congrArg (fun μ => chainIntegral _ μ i.surface.chain)
          (FurtherTheory.WessZuminoWitten.gaugeForm_const D.form _ 1)).trans (chainIntegral_zero _)
      · show op (Γ.1 y)⁻¹ • s y = s y
        rw [hΓ, Pi.one_apply, inv_one, op_one, one_smul]
    rw [hinv sc S.toBordered x s Γ (F, i), he S x F i.surface i rfl, hs, hβ c]
    exact hphase _ _ _ _
  · show ‖(inv sc (withData W η r')).symm (m sc W η r r' δ h κ (inv sc (withData W η r) x))‖ = _
    rw [LinearIsometryEquiv.norm_map, hm, LinearIsometryEquiv.norm_map]
  · have h1 := hm' sc W η r r' δ h κ (inv sc (withData W η r) x) q q' eq
    rwa [← (inv sc (withData W η r')).apply_symm_apply (m sc W η r r' δ h κ _)] at h1
  · refine (inv sc (withData W η r'')).injective ?_
    show inv sc _ ((inv sc _).symm (m sc W η r' r'' δ' h' κ' (inv sc _ ((inv sc _).symm
      (m sc W η r r' δ h κ (inv sc _ x)))))) =
        inv sc _ ((inv sc _).symm (m sc W η r r'' δ'' h'' κ'' (inv sc _ x)))
    rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply]
    exact change_comp h h' h'' hκ (hm' sc W η r r' δ h κ _) (hm' sc W η r' r'' δ' h' κ' _)
      (hm' sc W η r r'' δ'' h'' κ'' _)
  · obtain ⟨x, hx, hxs⟩ := exists_smooth_unit D h
    refine ⟨fun v => (inv sc (withData W (η v) (r v))).symm (x v), fun v => ?_, ?_⟩
    · rw [LinearIsometryEquiv.norm_map, hx]
    · simpa only [LinearIsometryEquiv.apply_symm_apply] using hxs

/-- **The Chern–Simons lines of universal data extend to bordered fields.** -/
theorem nonempty_lineExtension (D : UniversalData I G ξ lam) : Nonempty (LineExtension D) :=
  let ⟨L, _⟩ := exists_lineExtension D
  ⟨L⟩

end ChernSimons.UniversalData
