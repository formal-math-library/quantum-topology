/-
Links that show pictures of the framed Homfly relations have diagrams that show these pictures.
-/
import Canon.Lemmas.Homfly.DiagramSkein.ChartPosition
import Canon.Lemmas.Homfly.DiagramSkein.Squeeze
import Canon.Lemmas.Knot.Concordance

/-!
# Diagrams of links that show pictures of the Homfly relations

Framed links over a plane surface that show pictures of the framed Homfly relations in one
coordinate cube, and agree outside the cube, have diagrams that show the same pictures in one
coordinate square, and agree outside the square.

## Main results

* `Homfly.strands_eq_fromAbove`: the strands of a diagram of a link.
* `Homfly.exists_hasDiagram_of_showsPicture`: the diagrams.
-/

open Diagram Function Set Skein Skein.Fibred TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace Homfly

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The strands of the diagram of a link are the tangents of the link, seen from above. -/
theorem strands_eq_fromAbove {n : ℕ} {D : PlaneDiagram n} {K : Knot.Link (𝓡 3) R3 n}
    (h : D.IsProjectionOf K) {X : Set (R3 × R3 × R3)}
    (hX : ∀ q ∈ X, ∃ i t, ∃ a > (0 : ℝ), q.1 = K i t ∧ q.2.1 = a • deriv (K i) t)
    (hX' : ∀ i t, ∀ a > (0 : ℝ), ∃ w, (K i t, a • deriv (K i) t, w) ∈ X) :
    strands D = fromAbove X := by
  have hover : ∀ i t, D.IsOver i t ↔
      ∃ q ∈ X, vertProj q.1 = vertProj (K i t) ∧ q.1 2 < K i t 2 := fun i t => by
    constructor
    · intro ho
      obtain ⟨j, s, hs, hne⟩ := D.isOver_crossing ho
      obtain ⟨w, hw⟩ := hX' j s 1 one_pos
      exact ⟨_, hw, by rw [← h.1, ← h.1, hs], (h.2 i j t s hs hne).1 ho⟩
    · rintro ⟨q, hq, hp, hlt⟩
      obtain ⟨j, s, a, -, hqs, -⟩ := hX q hq
      rw [hqs] at hp hlt
      refine (h.2 i j t s (by rw [h.1, h.1, hp]) fun hsame => ?_).2 hlt
      rw [PlaneDiagram.link_apply_eq_of_sameParam K hsame] at hlt
      exact lt_irrefl _ hlt
  have hd : ∀ i t, deriv (D i) t = vertProj (deriv (K i) t) := fun i t => by
    rw [← deriv_vertProj_comp ((K.contDiff i).differentiable (by simp) t)]
    exact congrArg (fun f => deriv f t) (funext (h.1 i))
  have hsm : ∀ (a : ℝ) (v : R3), vertProj (a • v) = a • vertProj v := fun a v =>
    vertProjL.map_smul a v
  ext y
  constructor
  · rintro ⟨i, t, a, ha, rfl⟩
    obtain ⟨w, hw⟩ := hX' i t a ha
    exact ⟨_, hw, Prod.ext (h.1 i t).symm (Prod.ext ((hsm _ _).trans (by rw [hd]))
      (propext (hover i t).symm))⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨i, t, a, ha, h1, h2⟩ := hX q hq
    refine ⟨i, t, a, ha, Prod.ext ((congrArg vertProj h1).trans (h.1 i t).symm)
      (Prod.ext (by rw [hd, ← hsm, ← h2]) ?_)⟩
    simp only [h1]
    exact propext (hover i t).symm

/-- Strands over a set `S` of the plane only depend on the framed points over `S`. -/
private theorem fromAbove_inter_subset {X Y : Set (R3 × R3 × R3)} {S : Set R2}
    (h : ∀ q : R3 × R3 × R3, vertProj q.1 ∈ S → (q ∈ X ↔ q ∈ Y)) :
    fromAbove X ∩ Prod.fst ⁻¹' S ⊆ fromAbove Y ∩ Prod.fst ⁻¹' S := by
  rintro _ ⟨⟨q, hq, rfl⟩, hS⟩
  refine ⟨⟨q, (h q hS).1 hq, Prod.ext rfl (Prod.ext rfl (propext ?_))⟩, hS⟩
  exact exists_congr fun q' => and_congr_left fun hq' => (h q' (hq'.1 ▸ hS)).symm

/-- Strands over a set `S` of the plane only depend on the framed points over `S`. -/
private theorem fromAbove_inter_eq {X Y : Set (R3 × R3 × R3)} {S : Set R2}
    (h : ∀ q : R3 × R3 × R3, vertProj q.1 ∈ S → (q ∈ X ↔ q ∈ Y)) :
    fromAbove X ∩ Prod.fst ⁻¹' S = fromAbove Y ∩ Prod.fst ⁻¹' S :=
  (fromAbove_inter_subset h).antisymm (fromAbove_inter_subset fun q hq => (h q hq).symm)

/-- The picture `P` in a chart `ψ` over the chart `g` of the plane, seen from above. -/
private theorem fromAbove_image {ψ : R3 → R3} {g : R2 → R2} (hg : Injective g)
    (hψ : ∀ q, vertProj (ψ q) = g (vertProj q))
    (hdψ : ∀ q w, vertProj (fderiv ℝ ψ q w) = fderiv ℝ g (vertProj q) (vertProj w))
    (hlt : ∀ q q', vertProj q = vertProj q' → (ψ q 2 < ψ q' 2 ↔ q 2 < q' 2))
    (P : Set (R3 × R3 × R3)) :
    fromAbove ((fun q => (ψ q.1, fderiv ℝ ψ q.1 q.2.1, fderiv ℝ ψ q.1 q.2.2)) '' P) =
      (fun q => (g q.1, fderiv ℝ g q.1 q.2.1, q.2.2)) '' fromAbove P := by
  rw [fromAbove, fromAbove, image_image, image_image]
  refine image_congr fun q _ => Prod.ext (hψ _) (Prod.ext (hdψ _ _) (propext ?_))
  simp only [exists_mem_image, hψ, hg.eq_iff]
  exact exists_congr fun q' => and_congr_right fun _ => and_congr_right fun hqq => hlt _ _ hqq

/-- A link over an open subset of the plane whose curves have regular shadows has a diagram. -/
private theorem exists_isProjectionOf {U : Opens R2} {n : ℕ} {c : Fin n → ℝ → spaceOver U}
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, R3) ∞ (c i))
    (h : IsRegularOver (orientationOver U) (projOver U) c univ) {K : Knot.Link (𝓡 3) R3 n}
    (hK : ∀ i t, K i t = c i (t / (2 * Real.pi))) : ∃ D : PlaneDiagram n, D.IsProjectionOf K := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have hd (i t) : vertProj (deriv (K i) t) =
      (2 * Real.pi)⁻¹ • vertProj (deriv (fun s => (c i s : R3)) (t / (2 * Real.pi))) := by
    rw [show K i = fun t => (c i (t / (2 * Real.pi)) : R3) from funext (hK i),
      Writhe.deriv_comp_div (γ := fun s => (c i s : R3))
        ((contMDiff_subtype_val.comp (hc i)).contDiff.differentiable (by simp)) t]
    exact vertProjL.map_smul _ _
  have hsame : ∀ {i j : Fin n} {s t : ℝ},
      (i = j ∧ ∃ k : ℤ, t / (2 * Real.pi) = s / (2 * Real.pi) + k) → SameParam i j s t := by
    rintro i j s t ⟨rfl, k, hk⟩
    refine ⟨rfl, -k, ?_⟩
    rw [div_eq_iff hπ, add_mul, div_mul_cancel₀ _ hπ] at hk
    push_cast
    linarith
  obtain ⟨h1, h2⟩ := h.vertProj_deriv hc
  refine ⟨_, PlaneDiagram.isProjectionOf_ofLink K (fun i t h0 => h1 i (t / (2 * Real.pi)) ?_)
    (fun i j s t hp hne => ?_) fun i j k s t u hp hp' => ?_⟩
  · rw [hd] at h0
    exact (smul_eq_zero.1 h0).resolve_left (inv_ne_zero hπ)
  · rw [hK, hK] at hp
    rw [hd, hd]
    have h3 := h2 i j _ _ hp fun h => hne (hsame h)
    rw [LinearIndependent.pair_iff] at h3 ⊢
    intro a b hab
    have h4 := h3 (a * (2 * Real.pi)⁻¹) (b * (2 * Real.pi)⁻¹) (by rw [← hab, smul_smul, smul_smul])
    exact ⟨(mul_eq_zero.1 h4.1).resolve_right (inv_ne_zero hπ),
      (mul_eq_zero.1 h4.2).resolve_right (inv_ne_zero hπ)⟩
  · rw [hK, hK] at hp hp'
    exact (h.2.2 i j k _ _ _ (mem_univ _) (Subtype.ext hp) (Subtype.ext hp')).imp hsame
      (Or.imp hsame hsame)

/-- Maps that agree on the kept box have the same differentials there. -/
private theorem fderiv_eq_of_eqOn_keptBox {f g : R3 → R3} (h : EqOn f g keptBox) {q : R3}
    (hq : q ∈ keptBox) (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) :
    fderiv ℝ f q = fderiv ℝ g q := by
  have hconv : Convex ℝ keptBox := by
    have h1 : ∀ {x y a b r : ℝ}, |x| ≤ r → |y| ≤ r → 0 ≤ a → 0 ≤ b → a + b = 1 →
        |a * x + b * y| ≤ r := fun {x y a b r} hx hy ha hb hab => by
      have h2 := abs_le.1 hx
      have h3 := abs_le.1 hy
      obtain rfl : b = 1 - a := by linarith
      rw [abs_le]
      constructor <;> nlinarith
    exact fun x hx y hy a b ha hb hab => ⟨h1 hx.1 hy.1 ha hb hab, h1 hx.2.1 hy.2.1 ha hb hab,
      h1 hx.2.2 hy.2.2 ha hb hab⟩
  have ho : ∀ (k : Fin 3) (r : ℝ), IsOpen {q : R3 | |q k| < r} := fun k r =>
    isOpen_lt (by fun_prop) continuous_const
  have hint : (interior keptBox).Nonempty :=
    ⟨0, mem_interior.2 ⟨{q | |q 0| < 13 / 5} ∩ ({q | |q 1| < 13 / 5} ∩ {q | |q 2| < 14 / 5}),
      fun q hq => ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩, (ho 0 _).inter ((ho 1 _).inter (ho 2 _)),
      by norm_num⟩⟩
  have hu := uniqueDiffOn_convex hconv hint q hq
  rw [← hf.fderivWithin hu, ← hg.fderivWithin hu]
  exact fderivWithin_congr h (h hq)

/-- A diffeomorphism of the space over an open subset of the plane is a map of space that is
differentiable there. -/
private theorem exists_extension {U : Opens R2}
    (Θ : spaceOver U ≃ₘ⟮𝓘(ℝ, R3), 𝓘(ℝ, R3)⟯ spaceOver U) :
    ∃ T : R3 → R3, (∀ z : spaceOver U, T z = Θ z) ∧ ∀ z : spaceOver U, DifferentiableAt ℝ T z := by
  classical
  have h0 : ∀ z : spaceOver U,
      (if hx : (z : R3) ∈ spaceOver U then (Θ ⟨z, hx⟩ : R3) else z) = Θ z := fun z => dif_pos z.2
  refine ⟨fun x => if hx : x ∈ spaceOver U then (Θ ⟨x, hx⟩ : R3) else x, h0, fun z => ?_⟩
  have h1 := contMDiffAt_subtype_iff (I := 𝓘(ℝ, R3)) (I' := 𝓘(ℝ, R3)) (n := ∞) (U := spaceOver U)
    (f := fun x => if hx : x ∈ spaceOver U then (Θ ⟨x, hx⟩ : R3) else x) (x := z)
  rw [funext h0] at h1
  exact (h1.1 (contMDiff_subtype_val.comp Θ.contMDiff z)).contDiffAt.differentiableAt (by simp)

/-- **Diagrams of links that show pictures.**  Framed links over the interior of `F` show crossings
and smoothings, or small circles and nothing, in one coordinate cube and agree outside.  Then they
have diagrams that show the same pictures, from above, in one coordinate square and are the same
outside. -/
theorem exists_hasDiagram_of_showsPicture {F : Set ℂ} {φ : R3 → R3}
    (hφ : IsChartIn (thickening F) φ) {ι : Type*} [Finite ι] {P : ι → Set (R3 × R3 × R3)}
    (hP : (∀ k, P k ∈ ({positiveCrossing, negativeCrossing, orientedSmoothing} :
      Set (Set (R3 × R3 × R3)))) ∨ ∀ k, P k ∈ ({∅, trivialCircle} : Set (Set (R3 × R3 × R3))))
    {L : ι → ClosedLink F} (hL : ∀ k, ShowsPicture φ (P k) (L k))
    (hoff : ∀ k l, AgreeOff φ (L k) (L l)) :
    ∃ (g : R2 → R2) (D : ∀ k, PlaneDiagram (L k).1.2.1), IsSquareIn (planeInterior F) g ∧
      (∀ k, HasDiagram (L k) (D k)) ∧ (∀ k, ShowsFromAbove g (P k) (D k)) ∧
      ∀ k l, SameOff g (D k) (D l) := by
  -- the pictures
  have hPP : ∀ k, IsPlanePicture (P k) := fun k => hP.elim
    (fun h => (isPlanePicture_of_mem_crossings (h k)).1)
    fun h => (isPlanePicture_of_mem_circles (h k)).1
  have hPo : (∀ k, P k \ middle = halfAxes) ∨ ∀ k, P k \ middle = ∅ :=
    hP.imp (fun h k => (isPlanePicture_of_mem_crossings (h k)).2)
      fun h k => (isPlanePicture_of_mem_circles (h k)).2
  -- the links in the space over the interior
  let U : Opens R2 := ⟨planeInterior F, isOpen_planeInterior F⟩
  have hcU : ∀ k j t, ((L k).1.2.2.2 j).1 t ∈ spaceOver U := fun k => (L k).2.2.2.2.2.2.2.1
  have hpt : ∀ k, ∀ q ∈ (L k).1.points, q.1 ∈ φ '' standardBall → ∃ r ∈ P k, r.1 ∈ standardBall ∧
      q = (φ r.1, fderiv ℝ φ r.1 r.2.1, fderiv ℝ φ r.1 r.2.2) := fun k q hq hqb => by
    obtain ⟨r, hr, hrq⟩ := (hL k).subset ⟨hq, hqb⟩
    exact ⟨r, hr.1, hr.2, hrq.symm⟩
  obtain ⟨Θ, e, ψ, hΘ, hΘ0, h, he, hbox, hfree, hreg⟩ :=
    exists_diffeomorph_family_standard_position (U := U) hφ.1 hφ.2 hPP
      (fun k => (L k).2.isFramed) hcU fun k j t ht => by
        obtain ⟨r, hr, hrb, hrq⟩ := hpt k _ ((L k).2.mem_points_iff.2
          ⟨j, t, 1, 1, 0, one_pos, one_pos, rfl⟩) ht
        simp only [one_smul, zero_smul, add_zero, Prod.mk.injEq] at hrq
        exact ⟨r, hr, hrb, hrq⟩
  obtain ⟨σ, hσ, hσi, hσd, hσS, hσP⟩ := exists_squeeze
  -- the links during the isotopy
  let K : ∀ k, Knot.Link (𝓡 3) (spaceOver U) (L k).1.2.1 := fun k =>
    (L k).2.link.restrict (spaceOver U) fun j t => hcU k j _
  let G : ∀ k, ℝ → Knot.Link (𝓡 3) R3 (L k).1.2.1 := fun k u =>
    ((K k).mapDiffeo (Θ u)).map Subtype.val contMDiff_subtype_val Subtype.val_injective fun x => by
      rw [Manifold.mfderiv_opens_subtype_val]
      exact injective_id
  have hcs : ∀ k j, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, R3) ∞
      fun t => (⟨((L k).1.2.2.2 j).1 t, hcU k j t⟩ : spaceOver U) := fun k j =>
    (ContMDiff.subtypeVal_comp_iff (spaceOver U) _).1 ((L k).2.isFramed.contDiff j).contMDiff
  choose D hD using fun k => exists_isProjectionOf (K := G k 1)
    (fun j => (Θ 1).contMDiff.comp (hcs k j)) (hreg k) fun j t => rfl
  -- the end of the isotopy as a map of space
  obtain ⟨T, hT, hTd⟩ := exists_extension (Θ 1)
  have hkept : ∀ q ∈ keptBox, q ∈ standardBall := fun q hq k => by
    fin_cases k
    exacts [hq.1.trans (by norm_num), hq.2.1.trans (by norm_num), hq.2.2.trans (by norm_num)]
  have hφU : ∀ q ∈ standardBall, φ q ∈ spaceOver U := fun q hq => hφ.2 ⟨q, hq, rfl⟩
  have hTφ : EqOn (T ∘ φ) (fun q => (ψ q : R3)) keptBox := fun q hq =>
    (hT ⟨φ q, hφU q (hkept q hq)⟩).trans (congrArg Subtype.val (hbox q hq ⟨φ q, _⟩ rfl))
  have hTφ' : ∀ q ∈ keptBox, ∀ w, fderiv ℝ T (φ q) (fderiv ℝ φ q w) =
      fderiv ℝ (fun q => (ψ q : R3)) q w := fun q hq w => by
    have h1 := (hTd ⟨φ q, hφU q (hkept q hq)⟩).hasFDerivAt.comp q
      (hφ.1.contDiff.differentiable (by simp) q).hasFDerivAt
    rw [← fderiv_eq_of_eqOn_keptBox hTφ hq h1.differentiableAt
      (h.contDiff_val.differentiable (by simp) q), h1.fderiv]
    rfl
  -- the framed points at the end of the isotopy
  let X : ι → Set (R3 × R3 × R3) := fun k =>
    (fun q => (T q.1, fderiv ℝ T q.1 q.2.1, fderiv ℝ T q.1 q.2.2)) '' (L k).1.points
  have hGd : ∀ k j t, deriv (G k 1 j) t = (2 * Real.pi)⁻¹ •
      fderiv ℝ T (((L k).1.2.2.2 j).1 (t / (2 * Real.pi)))
        (deriv ((L k).1.2.2.2 j).1 (t / (2 * Real.pi))) := fun k j t => by
    have h1 : G k 1 j = fun t => T ((L k).2.link j t) :=
      funext fun t => (hT ⟨_, hcU k j (t / (2 * Real.pi))⟩).symm
    have h2 := (hTd ⟨_, hcU k j (t / (2 * Real.pi))⟩).hasFDerivAt.comp_hasDerivAt t
      (((L k).2.link.contDiff j).differentiable (by simp) t).hasDerivAt
    rw [h1]
    refine h2.deriv.trans ?_
    rw [← map_smul]
    exact congrArg _ ((L k).2.isFramed.deriv_link j t)
  have hstr : ∀ k, strands (D k) = fromAbove (X k) := fun k => by
    have hπ : 0 < 2 * Real.pi := by positivity
    refine strands_eq_fromAbove (hD k) ?_ fun j t a ha => ?_
    · rintro _ ⟨q, hq, rfl⟩
      obtain ⟨j, t, a, e', b, ha, -, rfl⟩ := (L k).2.mem_points_iff.1 hq
      have ht : 2 * Real.pi * t / (2 * Real.pi) = t := mul_div_cancel_left₀ _ hπ.ne'
      refine ⟨j, 2 * Real.pi * t, a * (2 * Real.pi), mul_pos ha hπ, ?_, ?_⟩
      · refine Eq.trans ?_ (hT ⟨_, hcU k j (2 * Real.pi * t / (2 * Real.pi))⟩)
        simp only [ht]
      · rw [hGd, ht, smul_smul, mul_inv_cancel_right₀ hπ.ne']
        exact map_smul _ _ _
    · refine ⟨_, _, (L k).2.mem_points_iff.2 ⟨j, t / (2 * Real.pi), a * (2 * Real.pi)⁻¹, 1, 0,
        mul_pos ha (inv_pos.2 hπ), one_pos, rfl⟩, Prod.ext ?_ (Prod.ext ?_ rfl)⟩
      · exact hT ⟨_, hcU k j (t / (2 * Real.pi))⟩
      · simp only [hGd, map_smul, smul_smul]
  -- the square
  have htgt : ∀ p : R2, p ∈ e.target := fun p => h.target_eq ▸ mem_univ p
  have hei : Injective fun p => (e.symm p : R2) := fun p p' hpp =>
    e.symm.injOn (htgt p) (htgt p') (Subtype.ext hpp)
  have hS : (fun p => (e.symm (σ p) : R2)) '' standardSquare =
      (fun p => (e.symm p : R2)) '' {p | ∀ k, |p k| ≤ 13 / 5} := by
    rw [← hσS, image_image]
  have hbox' : ∀ k, ∀ r ∈ P k, (∀ i, |vertProj r.1 i| ≤ 13 / 5) → r.1 ∈ keptBox :=
    fun k r hr h01 => ⟨h01 0, h01 1, by
      rcases (hPP k).flat r hr with h2 | h2
      · rw [h2, abs_zero]
        norm_num
      · exact (h2 2).trans (by norm_num)⟩
  -- the framed points over the square
  have hin : ∀ k, ∀ q : R3 × R3 × R3,
      vertProj q.1 ∈ (fun p => (e.symm p : R2)) '' {p | ∀ k, |p k| ≤ 13 / 5} →
      (q ∈ X k ↔ q ∈ (fun r => ((ψ r.1 : R3), fderiv ℝ (fun q => (ψ q : R3)) r.1 r.2.1,
        fderiv ℝ (fun q => (ψ q : R3)) r.1 r.2.2)) '' P k) := fun k q hq => by
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨v, hv, hvp⟩ := hq
      obtain ⟨j, t, _, _, _, -, -, hpc⟩ := (L k).2.mem_points_iff.1 hp
      have hp1 : p.1 = ((L k).1.2.2.2 j).1 t := congrArg Prod.fst hpc
      obtain ⟨x, hx, hcx⟩ := hfree k j t v hv (Subtype.ext ((congrArg vertProj
        ((hT ⟨_, hcU k j t⟩).symm.trans (congrArg T hp1.symm))).trans hvp.symm))
      obtain ⟨r, hr, hrb, rfl⟩ := hpt k p hp ⟨x, hkept x hx, (hp1.trans hcx).symm⟩
      obtain rfl : r.1 = x := hφ.1.2.2 hrb (hkept x hx) (hp1.trans hcx)
      exact ⟨r, hr, Prod.ext (hTφ hx).symm (Prod.ext (hTφ' _ hx _).symm (hTφ' _ hx _).symm)⟩
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨v, hv, hvr⟩ := hq
      have hx : r.1 ∈ keptBox := hbox' k r hr (by
        rwa [← hei (hvr.trans (h.vertProj_val r.1))])
      exact ⟨_, ((hL k).superset ⟨r, ⟨hr, hkept _ hx⟩, rfl⟩).1,
        Prod.ext (hTφ hx) (Prod.ext (hTφ' _ hx _) (hTφ' _ hx _))⟩
  -- the framed points outside the square
  have hout : ∀ k l, ∀ q : R3 × R3 × R3,
      vertProj q.1 ∉ (fun p => (e.symm p : R2)) '' {p | ∀ k, |p k| ≤ 13 / 5} →
      q ∈ X k → q ∈ X l := by
    rintro k l _ hq ⟨p, hp, rfl⟩
    by_cases hpb : p.1 ∈ φ '' standardBall
    · obtain ⟨r, hr, hrb, rfl⟩ := hpt k p hp hpb
      have hrm : r ∉ middle := fun hm => hq (by
        have hx : r.1 ∈ keptBox := hbox' k r hr fun i => by
          fin_cases i
          exacts [hm.1.trans (by norm_num), hm.2.trans (by norm_num)]
        refine ⟨vertProj r.1, fun i => ?_, ?_⟩
        · fin_cases i
          exacts [hx.1, hx.2.1]
        · exact (h.vertProj_val r.1).symm.trans (congrArg vertProj (hTφ hx).symm))
      have hrl : r ∈ P l \ middle := by
        rcases hPo with h1 | h1
        · rw [h1 l, ← h1 k]
          exact ⟨hr, hrm⟩
        · exact absurd (show r ∈ P k \ middle from ⟨hr, hrm⟩) (by rw [h1 k]; exact notMem_empty _)
      exact ⟨_, ((hL l).superset ⟨r, ⟨hrl.1, hrb⟩, rfl⟩).1, rfl⟩
    · exact ⟨p, ((hoff k l).subset ⟨hp, hpb⟩).1, rfl⟩
  have hgc : ContDiff ℝ ∞ fun p => (e.symm (σ p) : R2) := h.contDiff_symm_val.comp hσ
  have hgd : ∀ p, fderiv ℝ (fun p => (e.symm (σ p) : R2)) p =
      (fderiv ℝ (fun p => (e.symm p : R2)) (σ p)).comp (fderiv ℝ σ p) := fun p =>
    ((h.contDiff_symm_val.differentiable (by simp) (σ p)).hasFDerivAt.comp p
      (hσ.differentiable (by simp) p).hasFDerivAt).fderiv
  refine ⟨fun p => (e.symm (σ p) : R2), D, ⟨hgc, fun p => ?_, (hei.comp hσi).injOn, ?_⟩,
    fun k => ?_, fun k => ?_, fun k l => ?_⟩
  · rw [hgd]
    exact (LinearMap.det_comp _ _).trans_gt (mul_pos (he _) (hσd p))
  · rintro _ ⟨p, -, rfl⟩
    exact (e.symm (σ p)).2
  · refine ⟨G k, fun i => ?_, fun u i t => ((Θ u) _).2, ?_, hD k⟩
    · exact (contMDiff_subtype_val.comp (hΘ.comp (contDiff_fst.contMDiff.prodMk
        ((hcs k i).comp (contDiff_snd.div_const (2 * Real.pi)).contMDiff)))).contDiff
    · exact Knot.Link.ext fun i t => congrArg Subtype.val (hΘ0 _)
  · have h1 := hσP (P k) (hPo.imp (fun h => h k) fun h => h k)
    rw [ShowsFromAbove, hS, hstr, fromAbove_inter_eq (hin k), fromAbove_image hei h.vertProj_val
      h.vertProj_fderiv_val (fun q q' hq => h.apply_two_lt_iff he hq), ← image_inter_preimage]
    refine (congrArg (fun A => _ '' (fromAbove (P k) ∩ Prod.fst ⁻¹' A))
      (hei.preimage_image _)).trans ?_
    rw [← h1, image_image]
    simp only [hgd]
    rfl
  · rw [SameOff, hS, hstr, hstr]
    exact fromAbove_inter_eq (S := _ᶜ) fun q hq => ⟨hout k l q hq, hout l k q hq⟩

end Homfly
