/-
Foams off the plane over the axis, cut into their two halves.
-/
import Canon.Lemmas.FurtherProofs.SplitProduct.PartFoam
import Canon.Lemmas.FurtherProofs.SplitProduct.Unions

/-!
# Cutting a foam at the axis

A foam between split webs with no point over the axis `x = 0` is the placed union, multiplying
decorations, of its parts over the two half planes, which are foams between the parts of the webs.

* `FurtherProofs.SplitProduct.Piece`: a web is the part of another over a half plane.
* `FurtherProofs.SplitProduct.partBetween`: the part of a foam over a half plane.
* `FurtherProofs.SplitProduct.exists_split`: **a foam off the axis is a union of two foams.**
-/

namespace FurtherProofs.SplitProduct

open GlFoam GlFoam.Triangulation FoamCat Set

set_option maxSynthPendingDepth 3

variable {σ : ℝ} {Γ Δ Θ Γ' Δ' Θ' : PlaneWeb}

/-- The web `Γ` is the part of `Θ` with `σ x > 0`. -/
structure Piece (σ : ℝ) (Γ Θ : PlaneWeb) where
  /-- Where its segments are among those of `Θ`. -/
  edge : Fin Γ.numEdges → Fin Θ.numEdges
  /-- They start where they started. -/
  tail_eq : ∀ e, Θ.tail (edge e) = Γ.tail e
  /-- They end where they ended. -/
  head_eq : ∀ e, Θ.head (edge e) = Γ.head e
  /-- They are as thick as they were. -/
  thickness_eq : ∀ e, Θ.thickness (edge e) = Γ.thickness e
  /-- They lie over the half plane. -/
  inside : ∀ e, 0 < σ * (Γ.tail e).1 ∧ 0 < σ * (Γ.head e).1
  /-- All segments there are among them. -/
  cover : ∀ e', 0 < σ * ((Θ.tail e').1 + (Θ.head e').1) → e' ∈ range edge

/-- The left piece of a split web. -/
def WebUnion.leftPiece (V : WebUnion Γ Δ Θ) : Piece (-1) Γ Θ where
  edge e := V.edge (.inl e)
  tail_eq _ := V.tail_eq _
  head_eq _ := V.head_eq _
  thickness_eq _ := V.thickness_eq _
  inside := V.neg_left
  cover e' he := by
    obtain ⟨y | y, rfl⟩ := V.edge.surjective e'
    · exact ⟨y, rfl⟩
    · rw [V.tail_eq, V.head_eq] at he
      obtain ⟨_, _⟩ := V.right y
      simp only [Sum.elim_inr] at he
      linarith

/-- The right piece of a split web. -/
def WebUnion.rightPiece (V : WebUnion Γ Δ Θ) : Piece 1 Δ Θ where
  edge e := V.edge (.inr e)
  tail_eq _ := V.tail_eq _
  head_eq _ := V.head_eq _
  thickness_eq _ := V.thickness_eq _
  inside := V.pos_right
  cover e' he := by
    obtain ⟨y | y, rfl⟩ := V.edge.surjective e'
    · rw [V.tail_eq, V.head_eq] at he
      obtain ⟨_, _⟩ := V.left y
      simp only [Sum.elim_inl] at he
      linarith
    · exact ⟨y, rfl⟩

/-- The centre of a fan is its last vertex. -/
theorem collarFan_centre (a b : ℝ × ℝ) (z z' : ℝ) (j : Fin 4) :
    collarFan a b z z' j 2 = ((1 / 2 : ℝ) • (a + b), (z + z') / 2) := by
  fin_cases j <;> rfl

variable (M : FoamBetween Θ Θ')

open Classical in
/-- The triangles over the half plane `σ x > 0`. -/
noncomputable def halfSet (σ : ℝ) : Finset (Fin M.numTriangles) :=
  Finset.univ.filter fun t => ∀ k, 0 < σ * (M.vertex t k).1.1

/-- These triangles, counted. -/
noncomputable def halfIndex (σ : ℝ) (i : Fin (halfSet M σ).card) : Fin M.numTriangles :=
  ((halfSet M σ).equivFin.symm i).1

theorem range_halfIndex : range (halfIndex M σ) = {t | ∀ k, 0 < σ * (M.vertex t k).1.1} := by
  classical
  ext t
  constructor
  · rintro ⟨i, rfl⟩
    exact (Finset.mem_filter.1 ((halfSet M σ).equivFin.symm i).2).2
  · intro ht
    refine ⟨(halfSet M σ).equivFin ⟨t, ?_⟩, by simp [halfIndex]⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩

variable (h : ∀ v ∈ foamSupport M, v.1.1 ≠ 0) (hσ : σ ≠ 0)
include h hσ

/-- A triangle with one point over the half plane lies over it. -/
theorem forall_half {t : Fin M.numTriangles} {v : Space} (hv : v ∈ convexHull ℝ (range (M.vertex t)))
    (hp : 0 < σ * v.1.1) : ∀ k, 0 < σ * (M.vertex t k).1.1 := by
  intro k
  by_contra hc
  push Not at hc
  have hk : M.vertex t k ∈ convexHull ℝ (range (M.vertex t)) :=
    subset_convexHull ℝ _ ⟨k, rfl⟩
  have hne : σ * (M.vertex t k).1.1 ≠ 0 :=
    mul_ne_zero hσ (h _ (mem_iUnion.2 ⟨t, hk⟩))
  set a := σ * v.1.1
  set b := σ * (M.vertex t k).1.1
  have hb : b < 0 := lt_of_le_of_ne hc hne
  have hab : 0 < a - b := by linarith
  have hz := (convex_convexHull ℝ (range (M.vertex t))) hv hk (a := -b / (a - b)) (b := a / (a - b))
    (div_nonneg (by linarith) hab.le) (div_nonneg hp.le hab.le)
    (by rw [← add_div, div_eq_one_iff_eq hab.ne']; ring)
  refine h _ (mem_iUnion.2 ⟨t, hz⟩) ((mul_eq_zero.1 (?_ : σ * _ = 0)).resolve_left hσ)
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  rw [show σ * (-b / (a - b) * v.1.1 + a / (a - b) * (M.vertex t k).1.1) =
    -b / (a - b) * a + a / (a - b) * b by ring]
  ring

theorem isPart_half : IsPart M.toDecoratedFoam (halfIndex M σ) :=
  ⟨fun i j e => (halfSet M σ).equivFin.symm.injective (Subtype.ext e), fun t k t' k' e => by
    have ht : ∀ k, 0 < σ * (M.vertex (halfIndex M σ t) k).1.1 :=
      (range_halfIndex M).subset ⟨t, rfl⟩
    rw [range_halfIndex]
    exact forall_half M h hσ (v := M.vertex t' k') (subset_convexHull ℝ _ ⟨k', rfl⟩)
      (by rw [e]; exact ht k)⟩

/-- A collar fan over a segment of the half plane lies over it. -/
theorem fan_mem {t : Fin M.numTriangles} {a b : ℝ × ℝ} {z z' : ℝ} {j : Fin 4} {r : Fin 3}
    (ht : ∀ k, M.vertex t (k + r) = collarFan a b z z' j k) (ha : 0 < σ * a.1)
    (hb : 0 < σ * b.1) : t ∈ range (halfIndex M σ) := by
  rw [range_halfIndex]
  refine forall_half M h hσ (v := M.vertex t (2 + r)) (subset_convexHull ℝ _ ⟨_, rfl⟩) ?_
  rw [ht, collarFan_centre]
  simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
  nlinarith

/-- The part of a foam over a half plane, between the parts of its webs there. -/
@[reducible]
noncomputable def partBetween (P : Piece σ Γ Θ) (P' : Piece σ Γ' Θ') : FoamBetween Γ Γ' where
  toDecoratedFoam := (isPart_half M h hσ).foam
  embedded := (isPart_half M h hσ).isEmbedded M.embedded
  mem_slab v hv := by
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    exact M.mem_slab _ (vertex_mem_points M.vertex (halfIndex M σ t) k)
  lower_collar := by
    obtain ⟨ε, hε, fan, hfan, honly⟩ := M.lower_collar
    have hin : ∀ x : Fin Γ.numEdges × Fin 4, fan (P.edge x.1, x.2) ∈ range (halfIndex M σ) := by
      rintro ⟨e, j⟩
      obtain ⟨-, r, hr⟩ := hfan (P.edge e) j
      exact fan_mem M h hσ hr (by rw [P.head_eq]; exact (P.inside e).2)
        (by rw [P.tail_eq]; exact (P.inside e).1)
    choose g hg using hin
    refine ⟨ε, hε, g, fun e j => ?_, fun t k hk => ?_⟩
    · obtain ⟨ht, r, hr⟩ := hfan (P.edge e) j
      refine ⟨?_, r, fun i => ?_⟩
      · show M.thickness (M.toFoam.facet (halfIndex M σ (g (e, j)))) = _
        rw [hg, ht, P.thickness_eq]
      · show M.vertex (halfIndex M σ (g (e, j))) _ = _
        rw [hg, hr, P.head_eq, P.tail_eq]
    · obtain ⟨⟨e', j⟩, he⟩ := honly (halfIndex M σ t) k hk
      obtain ⟨-, r, hr⟩ := hfan e' j
      rw [he] at hr
      have ht : ∀ i, 0 < σ * (M.vertex (halfIndex M σ t) i).1.1 :=
        (range_halfIndex M).subset ⟨t, rfl⟩
      have htail : 0 < σ * ((Θ.tail e').1 + (Θ.head e').1) := by
        have h2 := ht (2 + r)
        rw [hr, collarFan_centre] at h2
        simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul] at h2
        linarith
      obtain ⟨e, rfl⟩ := P.cover e' htail
      exact ⟨(e, j), (isPart_half M h hσ).injective (by rw [hg]; exact he)⟩
  upper_collar := by
    obtain ⟨ε, hε, fan, hfan, honly⟩ := M.upper_collar
    have hin : ∀ x : Fin Γ'.numEdges × Fin 4, fan (P'.edge x.1, x.2) ∈ range (halfIndex M σ) := by
      rintro ⟨e, j⟩
      obtain ⟨-, r, hr⟩ := hfan (P'.edge e) j
      exact fan_mem M h hσ hr (by rw [P'.tail_eq]; exact (P'.inside e).1)
        (by rw [P'.head_eq]; exact (P'.inside e).2)
    choose g hg using hin
    refine ⟨ε, hε, g, fun e j => ?_, fun t k hk => ?_⟩
    · obtain ⟨ht, r, hr⟩ := hfan (P'.edge e) j
      refine ⟨?_, r, fun i => ?_⟩
      · show M.thickness (M.toFoam.facet (halfIndex M σ (g (e, j)))) = _
        rw [hg, ht, P'.thickness_eq]
      · show M.vertex (halfIndex M σ (g (e, j))) _ = _
        rw [hg, hr, P'.head_eq, P'.tail_eq]
    · obtain ⟨⟨e', j⟩, he⟩ := honly (halfIndex M σ t) k hk
      obtain ⟨-, r, hr⟩ := hfan e' j
      rw [he] at hr
      have ht : ∀ i, 0 < σ * (M.vertex (halfIndex M σ t) i).1.1 :=
        (range_halfIndex M).subset ⟨t, rfl⟩
      have htail : 0 < σ * ((Θ'.tail e').1 + (Θ'.head e').1) := by
        have h2 := ht (2 + r)
        rw [hr, collarFan_centre] at h2
        simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul] at h2
        linarith
      obtain ⟨e, rfl⟩ := P'.cover e' htail
      exact ⟨(e, j), (isPart_half M h hσ).injective (by rw [hg]; exact he)⟩
  boundary_mem_planes s hs :=
    M.boundary_mem_planes (halfIndex M σ s.1, s.2) (((isPart_half M h hσ).isBoundary_iff s).2 hs)

theorem inHalf_partBetween (P : Piece σ Γ Θ) (P' : Piece σ Γ' Θ') :
    InHalf σ (partBetween M h hσ P P') := by
  intro v hv
  obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
  exact (range_halfIndex M).subset ⟨t, rfl⟩ k

theorem foamSupport_partBetween (P : Piece σ Γ Θ) (P' : Piece σ Γ' Θ') :
    foamSupport (partBetween M h hσ P P') = foamSupport M ∩ {v | 0 < σ * v.1.1} := by
  ext v
  simp only [foamSupport, mem_iUnion, mem_inter_iff]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨⟨halfIndex M σ t, ht⟩, convexHull_subset_half
      (F := partBetween M h hσ P P') (inHalf_partBetween M h hσ P P') t ht⟩
  · rintro ⟨⟨t, ht⟩, hp⟩
    obtain ⟨i, rfl⟩ := (range_halfIndex M).symm.subset (forall_half M h hσ ht hp)
    exact ⟨i, ht⟩

omit hσ in
/-- **A foam with no point over the axis is the union of its two halves.** -/
theorem exists_split (V : WebUnion Γ Δ Θ) (V' : WebUnion Γ' Δ' Θ') :
    ∃ (A : FoamBetween Γ Γ') (B : FoamBetween Δ Δ') (U : Union M.toFoam A.toFoam B.toFoam),
      U.IsPlaced ∧ U.Multiplies ∧ InHalf (-1) A ∧ InHalf 1 B ∧
      foamSupport A = foamSupport M ∩ {v | v.1.1 < 0} ∧
      foamSupport B = foamSupport M ∩ {v | 0 < v.1.1} ∧
      (IsUndecorated M → IsUndecorated A ∧ IsUndecorated B) := by
  have hn : (-1 : ℝ) ≠ 0 := by norm_num
  have hp : (1 : ℝ) ≠ 0 := one_ne_zero
  let A := partBetween M h hn V.leftPiece V'.leftPiece
  let B := partBetween M h hp V.rightPiece V'.rightPiece
  let U : Union M.toFoam A.toFoam B.toFoam :=
    { left := halfIndex M (-1)
      right := halfIndex M 1
      pointL := id
      pointR := id
      transL := (isPart_half M h hn).isTransport
      transR := (isPart_half M h hp).isTransport
      thicknessL := fun _ => rfl
      thicknessR := fun _ => rfl
      cover := fun t => by
        rw [range_halfIndex, range_halfIndex]
        have hv : M.vertex t 0 ∈ convexHull ℝ (range (M.vertex t)) :=
          subset_convexHull ℝ _ ⟨0, rfl⟩
        rcases (h _ (mem_iUnion.2 ⟨t, hv⟩)).lt_or_gt with hx | hx
        · exact Or.inl (forall_half M h hn hv (by linarith))
        · exact Or.inr (forall_half M h hp hv (by linarith))
      apart := fun v hv w hw =>
        points_apart (F := A) (G := B) (inHalf_partBetween M h hn _ _)
          (inHalf_partBetween M h hp _ _) hv hw }
  refine ⟨A, B, U, ⟨rfl, rfl⟩, multiplies_of_decoration U (fun g => ?_) (fun g => ?_),
    inHalf_partBetween M h hn _ _, inHalf_partBetween M h hp _ _, ?_, ?_,
    fun hu => ⟨fun f => hu _, fun f => hu _⟩⟩
  · induction g using Quot.ind with
    | _ t => rfl
  · induction g using Quot.ind with
    | _ t => rfl
  · rw [foamSupport_partBetween]
    simp
  · rw [foamSupport_partBetween]
    simp

end FurtherProofs.SplitProduct
