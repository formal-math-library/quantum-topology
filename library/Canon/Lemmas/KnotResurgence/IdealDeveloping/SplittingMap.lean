/-
The interior of an octahedral splitting is the space of the block model.
-/
import Canon.Lemmas.KnotResurgence.IdealDeveloping.CompleteShape
import Canon.Lemmas.KnotResurgence.IdealDeveloping.Holonomy
import Canon.Lemmas.KnotResurgence.IdealDeveloping.SplitPieces

/-!
# The hyperbolic structure of an octahedral splitting

The straightened tetrahedra of an octahedral splitting fill the pieces of the block model with all
parameters zero, and two points have one image exactly when they are glued.  So the interior of
the triangulation is the space of the model, whose complete structure places the tetrahedra: the
shapes are complete and develop with its holonomy.

## Main results

* `TuraevViro.IdealDeveloping.SplittingData.eqvGen_of_image_eq`: the fibres.
* `TuraevViro.IdealDeveloping.SplittingData.exists_homeomorph`: the homeomorphism.
* `FundamentalShadowLink.exists_isDevelopment_of_isOctahedralSplitting`,
  `FundamentalShadowLink.exists_developingHolonomy_of_isOctahedralSplitting`: the structure.
-/

noncomputable section

open Matrix Set Topology
open UpperHalfSpace (minkowskiPairing)
open Hyperbolic Hyperbolic.UpperHalfSpace
open FundamentalShadowLink (strandsAt equator)

namespace TuraevViro.IdealDeveloping

open GluedTetrahedra Octahedron

/-- The positions of the equator around a diagonal. -/
theorem equator_spec : ∀ (d : Fin 3) (k : Fin 4),
    equator (axisEnd d) k ∈ tetVertices d k ∧ equator (axisEnd d) (k + 1) ∈ tetVertices d k ∧
      equator (axisEnd d) k ≠ axisEnd d ∧ equator (axisEnd d) k ≠ axisEnd d + 3 ∧
      equator (axisEnd d) (k + 1) ≠ equator (axisEnd d) k ∧
      equator (axisEnd d) k ∉ tetVertices d (k + 1) ∧
      equator (axisEnd d) k ∉ tetVertices d (k + 2) ∧
      equator (axisEnd d) (k + 1) ∉ tetVertices d (k + 2) := by
  decide +kernel

/-- Only two tetrahedra around a diagonal have a given vertex of the equator. -/
theorem eq_of_equator_mem : ∀ (d : Fin 3) (k k' : Fin 4),
    equator (axisEnd d) (k + 1) ∈ tetVertices d k' → k' = k ∨ k' = k + 1 := by
  decide +kernel

/-- A triangle in a tetrahedron is its side off an end of the diagonal. -/
theorem exists_side_truncation : ∀ (d : Fin 3) (i k : Fin 4), strandsAt i ⊆ tetVertices d k →
    ∃ n, (n = axisEnd d ∨ n = axisEnd d + 3) ∧ n ∈ tetVertices d k ∧ n ∉ strandsAt i ∧
      (tetVertices d k).erase n = strandsAt i := by
  decide +kernel

/-- A hexagon in a tetrahedron is its side off an end of the diagonal. -/
theorem exists_side_hexagon : ∀ (d : Fin 3) (i k : Fin 4), (strandsAt i)ᶜ ⊆ tetVertices d k →
    ∃ n, (n = axisEnd d ∨ n = axisEnd d + 3) ∧ n ∈ tetVertices d k ∧ n ∈ strandsAt i ∧
      (tetVertices d k).erase n = (strandsAt i)ᶜ ∧ ∀ j, (strandsAt i)ᶜ ≠ strandsAt j := by
  decide +kernel

variable {g : ℕ} {D : FundamentalShadowLink g} {M : Type*} [TopologicalSpace M]
  {T : GluedTetrahedra M} {z : T.Tet → ℂ}

/-- A point on a side is glued to its image on the neighbouring side. -/
theorem eqvGen_neighbour {t : T.Tet} {a : Fin 4} {x : OpenTruncated} (hx : x.1 a = 0) :
    Relation.EqvGen (OpenStep T) (t, x)
      ((T.neighbourSide t a).1, permTruncated (T.gluingPerm t a) x) := by
  obtain ⟨f, b, h⟩ := T.exists_side_eq (t, a)
  obtain ⟨rfl, rfl⟩ : (T.side (f, b)).1 = t ∧ (T.side (f, b)).2 = a := by simp [h]
  cases b
  · rw [T.neighbourSide_side_false, T.gluingPerm_side_false]
    exact .rel _ _ ⟨f, rfl, hx, rfl, rfl⟩
  · rw [T.neighbourSide_side_true, T.gluingPerm_side_true]
    refine .symm _ _ (.rel _ _ ⟨f, rfl, ?_, rfl, ?_⟩)
    · simpa [T.perm_apex f] using hx
    · exact Subtype.ext (funext fun c => by simp)

namespace SplittingData

variable (σ : SplittingData D T z) (Y : D.BlockModel (0 : ConnectedComponents D.link → ℝ))
variable {t t' : T.Tet} {x x' : OpenTruncated}

/-- Tetrahedra are determined by their pieces and positions. -/
theorem eq_of_piece (h : σ.piece t = σ.piece t') (hk : (σ.octa t).2 = (σ.octa t').2) : t = t' :=
  σ.octa.injective (Prod.ext h hk)

/-- One point of a piece has one set of weights. -/
theorem strandWeight_congr (h : σ.piece t = σ.piece t')
    (hX : σ.straight Y t x = σ.straight Y t' x') :
    σ.strandWeight Y t x = σ.strandWeight Y t' x' := by
  refine admissible_unique (σ.admissible_strandWeight Y t x) ?_ fun i => ?_
  · rw [h]
    exact σ.admissible_strandWeight Y t' x'
  · rw [cornerSum_strandWeight, cornerSum_strandWeight, h, hX]

/-- A vertex without weight has coordinate zero. -/
theorem apply_eq_zero {a : Fin 4} (h : σ.strandWeight Y t x (σ.vert t a) = 0) : x.1 a = 0 := by
  rwa [strandWeight_vert, scaledWeight_eq_zero_iff] at h

theorem exists_vert_eq {n : Fin 6}
    (hn : n ∈ tetVertices (σ.diag (σ.piece t)) (σ.octa t).2) : ∃ a, σ.vert t a = n := by
  simpa [piece, ← σ.image_vert t] using hn

/-- A point without weight at the first vertex on the equator is glued to the next tetrahedron. -/
theorem exists_next {k : Fin 4} (hk : (σ.octa t).2 = k)
    (h0 : σ.strandWeight Y t x (equator (axisEnd (σ.diag (σ.piece t))) k) = 0) :
    ∃ t₁ x₁, σ.piece t₁ = σ.piece t ∧ (σ.octa t₁).2 = k + 1 ∧
      σ.straight Y t x = σ.straight Y t₁ x₁ ∧
      Relation.EqvGen (OpenStep T) (t, x) (t₁, x₁) := by
  subst hk
  set d := σ.diag (σ.piece t) with hd
  set k := (σ.octa t).2
  obtain ⟨hk0, hk1, hne1, hne2, hne, -, -, -⟩ := equator_spec d k
  obtain ⟨a, ha⟩ := σ.exists_vert_eq hk0
  obtain ⟨b, hb⟩ := σ.exists_vert_eq hk1
  have hba : b ≠ a := fun e => hne (by rw [← hb, ← ha, e])
  have hx : x.1 a = 0 := σ.apply_eq_zero Y (ha.symm ▸ h0)
  have h1 : σ.vert t a ≠ axisEnd d := ha ▸ hne1
  have h2 : σ.vert t a ≠ axisEnd d + 3 := ha ▸ hne2
  obtain ⟨hp, hX⟩ := σ.straight_equator Y hx h1 h2
  refine ⟨_, _, hp, ?_, hX, eqvGen_neighbour hx⟩
  obtain ⟨-, hv⟩ := σ.equator_side t a h1 h2
  set t₁ := (T.neighbourSide t a).1
  have hmem : equator (axisEnd d) (k + 1) ∈ tetVertices d (σ.octa t₁).2 := by
    rw [← hb, ← hv b hba, hd, ← hp, piece, ← σ.image_vert t₁]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine (eq_of_equator_mem d k _ hmem).resolve_left fun hk' => ?_
  have ht : t₁ = t := σ.eq_of_piece hp hk'
  have hfix : ∀ c ≠ a, T.gluingPerm t a c = c := fun c hc =>
    σ.injective_vert t (by rw [← hv c hc, ht])
  have h1' : T.gluingPerm t a = 1 := Equiv.ext fun c => by
    rcases eq_or_ne c a with rfl | hc
    · by_contra hne'
      have hne' : T.gluingPerm t c c ≠ c := hne'
      exact hne' ((T.gluingPerm t c).injective (hfix _ hne'))
    · exact hfix c hc
  have hsign := σ.orientedIdeal.sign_gluingPerm t a
  simp [h1'] at hsign

/-- **Equal points of one piece are glued.** -/
theorem eqvGen_of_straight_eq (h : σ.piece t = σ.piece t')
    (hX : σ.straight Y t x = σ.straight Y t' x') :
    Relation.EqvGen (OpenStep T) (t, x) (t', x') := by
  have hm := σ.strandWeight_congr Y h hX
  set d := σ.diag (σ.piece t) with hd
  have h0 : ∀ n, (n ∉ tetVertices d (σ.octa t).2 ∨ n ∉ tetVertices d (σ.octa t').2) →
      σ.strandWeight Y t x n = 0 := by
    rintro n (hn | hn)
    · exact by_contra fun h' => hn (σ.strandWeight_mem Y h')
    · refine by_contra fun h' => hn ?_
      rw [hd, h]
      exact σ.strandWeight_mem Y (hm ▸ h')
  have hsame : ∀ {t t' : T.Tet} {x x' : OpenTruncated}, σ.piece t = σ.piece t' →
      (σ.octa t).2 = (σ.octa t').2 → σ.straight Y t x = σ.straight Y t' x' →
      Relation.EqvGen (OpenStep T) (t, x) (t', x') := fun h hk hX => by
    obtain rfl := σ.eq_of_piece h hk
    obtain rfl := σ.straight_injective Y _ hX
    exact .refl _
  have hoffset : ∀ k k' : Fin 4, k' = k ∨ k' = k + 1 ∨ k' = k + 2 ∨ k = k' + 1 := by decide
  rcases hoffset (σ.octa t).2 (σ.octa t').2 with hk | hk | hk | hk
  · exact hsame h hk.symm hX
  · obtain ⟨-, -, -, -, -, hn, -, -⟩ := equator_spec d (σ.octa t).2
    obtain ⟨t₁, x₁, hp, hk₁, hX₁, e⟩ := σ.exists_next Y rfl (h0 _ (Or.inr (hk ▸ hn)))
    exact .trans _ _ _ e (hsame (hp.trans h) (hk₁.trans hk.symm) (hX₁.symm.trans hX))
  · obtain ⟨-, -, -, -, -, -, hn, hn'⟩ := equator_spec d (σ.octa t).2
    obtain ⟨t₁, x₁, hp, hk₁, hX₁, e⟩ := σ.exists_next Y rfl (h0 _ (Or.inr (hk ▸ hn)))
    obtain ⟨t₂, x₂, hp₂, hk₂, hX₂, e₂⟩ := σ.exists_next Y hk₁ (x := x₁) (by
      rw [hp, ← σ.strandWeight_congr Y hp.symm hX₁]
      exact h0 _ (Or.inr (hk ▸ hn')))
    refine .trans _ _ _ (.trans _ _ _ e e₂) (hsame ((hp₂.trans hp).trans h) ?_
      (hX₂.symm.trans (hX₁.symm.trans hX)))
    rw [hk₂, hk, add_assoc]
    rfl
  · obtain ⟨-, -, -, -, -, hn, -, -⟩ := equator_spec d (σ.octa t').2
    obtain ⟨t₁, x₁, hp, hk₁, hX₁, e⟩ := σ.exists_next Y rfl (t := t') (x := x') (by
      rw [← h, ← hm]
      exact h0 _ (Or.inl (hk ▸ hn)))
    exact .symm _ _ (.trans _ _ _ e
      (hsame (hp.trans h.symm) (hk₁.trans hk.symm) (hX₁.symm.trans hX.symm)))

/-- A point of a piece with given weights is straightened from every tetrahedron with these
vertices. -/
theorem exists_eqvGen_support {k : Fin 4} (t : T.Tet) (x : OpenTruncated)
    (h : ∀ n, σ.strandWeight Y t x n ≠ 0 → n ∈ tetVertices (σ.diag (σ.piece t)) k) :
    ∃ t₀ x₀, σ.piece t₀ = σ.piece t ∧ (σ.octa t₀).2 = k ∧
      σ.straight Y t₀ x₀ = σ.straight Y t x ∧
      Relation.EqvGen (OpenStep T) (t, x) (t₀, x₀) := by
  have hp : σ.piece (σ.octa.symm (σ.piece t, k)) = σ.piece t := by simp [piece]
  have hk : (σ.octa (σ.octa.symm (σ.piece t, k))).2 = k := by simp
  obtain ⟨x₀, hx₀⟩ := σ.exists_straight_eq Y (σ.octa.symm (σ.piece t, k))
    (σ.strandWeight_nonneg Y t x) (fun n hn => by rw [hp, hk]; exact h n hn)
    (fun i => by rw [hp]; exact σ.cornerSum_strandWeight Y t x i)
  exact ⟨_, x₀, hp, hk, hx₀, σ.eqvGen_of_straight_eq Y hp.symm hx₀.symm⟩

/-- A point of a hexagon is glued to its copy in the other layer. -/
theorem exists_eqvGen_hexagon {j : Fin 4}
    (hj : (Y.tet (σ.piece t).1).faceCoord (σ.straight Y t x) j = 0) :
    ∃ t₁ x₁, σ.piece t₁ = ((σ.piece t).1, !(σ.piece t).2) ∧
      σ.straight Y t₁ x₁ = σ.straight Y t x ∧
      Relation.EqvGen (OpenStep T) (t, x) (t₁, x₁) := by
  rw [← cornerSum_strandWeight, cornerSum_eq_zero_iff (σ.strandWeight_nonneg Y t x)] at hj
  obtain ⟨k, hk⟩ := exists_tet_hexagon (σ.diag (σ.piece t)) j
  obtain ⟨n, hn, hnk, hnj, herase, hne⟩ := exists_side_hexagon _ _ _ hk
  obtain ⟨t₀, x₀, hp, hk₀, hX, e⟩ := σ.exists_eqvGen_support Y t x (k := k)
    fun n' h' => hk (Finset.mem_compl.2 fun h'' => h' (hj n' h''))
  obtain ⟨a, rfl⟩ := σ.exists_vert_eq (t := t₀) (n := n) (by rw [hp, hk₀]; exact hnk)
  have hs : (Finset.univ.erase a).image (σ.vert t₀) = (strandsAt j)ᶜ := by
    rw [image_erase, hp, hk₀, herase]
  have hx : x₀.1 a = 0 := σ.apply_eq_zero Y (by
    rw [σ.strandWeight_congr Y hp hX]
    exact hj _ hnj)
  obtain ⟨hp₁, hX₁⟩ := σ.straight_hexagon Y hx (by rw [hp]; exact hn)
    (fun i => by rw [hs]; exact hne i)
  rw [hp] at hp₁
  exact ⟨_, _, hp₁, hX₁.symm.trans hX, .trans _ _ _ e (eqvGen_neighbour hx)⟩

/-- A point of a triangle is glued to its image beyond it. -/
theorem exists_eqvGen_triangle {i : Fin 4}
    (hi : ((Y.tet (σ.piece t).1).vertexGram *ᵥ
      (Y.tet (σ.piece t).1).faceCoord (σ.straight Y t x)) i = 0) :
    ∃ t₁ x₁, σ.piece t₁ =
        ((D.partner ((σ.piece t).1, i)).1, D.flipLayer ((σ.piece t).1, i) (σ.piece t).2) ∧
      σ.straight Y t₁ x₁ = Y.across (σ.piece t).1 i (σ.straight Y t x) ∧
      Relation.EqvGen (OpenStep T) (t, x) (t₁, x₁) := by
  rw [Y.mulVec_faceCoord_eq_zero_iff] at hi
  simp only [← cornerSum_strandWeight] at hi
  rw [two_mul_cornerSum_eq_iff (σ.strandWeight_nonneg Y t x)] at hi
  obtain ⟨k, hk⟩ := exists_tet_truncation (σ.diag (σ.piece t)) i
  obtain ⟨n, hn, hnk, hni, herase⟩ := exists_side_truncation _ _ _ hk
  obtain ⟨t₀, x₀, hp, hk₀, hX, e⟩ := σ.exists_eqvGen_support Y t x (k := k)
    fun n' h' => hk (hi n' h')
  obtain ⟨a, rfl⟩ := σ.exists_vert_eq (t := t₀) (n := n) (by rw [hp, hk₀]; exact hnk)
  have hs : (Finset.univ.erase a).image (σ.vert t₀) = strandsAt i := by
    rw [image_erase, hp, hk₀, herase]
  have hx : x₀.1 a = 0 := σ.apply_eq_zero Y (by
    rw [σ.strandWeight_congr Y hp hX]
    exact by_contra fun h' => hni (hi _ h'))
  obtain ⟨hp₁, hX₁⟩ := σ.straight_triangle Y hx (by rw [hp]; exact hn) hs
  rw [hp] at hp₁ hX₁
  refine ⟨_, _, hp₁, ?_, .trans _ _ _ e (eqvGen_neighbour hx)⟩
  rw [← hX₁, hX]

/-- **Points with one image are glued.** -/
theorem eqvGen_of_image_eq (h : σ.image Y t x = σ.image Y t' x') :
    Relation.EqvGen (OpenStep T) (t, x) (t', x') := by
  rcases Y.glue_eq_iff.1 h with ⟨hv, hX, hl⟩ | ⟨i, hi, hv, hX, hl⟩
  · by_cases hb : (σ.piece t).2 = (σ.piece t').2
    · exact σ.eqvGen_of_straight_eq Y (Prod.ext hv hb) hX
    · obtain ⟨j, hj⟩ := hl.resolve_left hb
      obtain ⟨t₁, x₁, hp, hX₁, e⟩ := σ.exists_eqvGen_hexagon Y hj
      refine .trans _ _ _ e (σ.eqvGen_of_straight_eq Y (hp.trans (Prod.ext hv ?_)) (hX₁.trans hX))
      exact (Bool.not_eq_eq_eq_not.2 (Bool.eq_not.2 hb) :)
  · simp only at hv hX
    by_cases hb : D.flipLayer ((σ.piece t).1, i) (σ.piece t).2 = (σ.piece t').2
    · obtain ⟨t₁, x₁, hp, hX₁, e⟩ := σ.exists_eqvGen_triangle Y hi
      exact .trans _ _ _ e
        (σ.eqvGen_of_straight_eq Y (hp.trans (Prod.ext hv.symm hb)) (hX₁.trans hX.symm))
    · obtain ⟨j, hj⟩ := hl.resolve_left hb
      obtain ⟨t₁, x₁, hp, hX₁, e⟩ := σ.exists_eqvGen_hexagon Y hj
      have hp' : (σ.piece t₁).1 = (σ.piece t).1 := (congrArg Prod.fst hp :)
      obtain ⟨t₂, x₂, hp₂, hX₂, e₂⟩ := σ.exists_eqvGen_triangle Y (t := t₁) (x := x₁) (i := i)
        (by rw [hp', hX₁]; exact hi)
      refine .trans _ _ _ (.trans _ _ _ e e₂) (σ.eqvGen_of_straight_eq Y ?_ ?_)
      · refine hp₂.trans (Prod.ext ?_ ?_)
        · simp only [hp']
          exact hv.symm
        · simp only [hp']
          rw [congrArg Prod.snd hp, FundamentalShadowLink.flipLayer_not]
          exact (Bool.not_eq_eq_eq_not.2 (Bool.eq_not.2 hb) :)
      · rw [hX₂, hp', hX₁]
        exact hX.symm

/-- Glued points have one image. -/
theorem image_eq_of_eqvGen (h : Relation.EqvGen (OpenStep T) (t, x) (t', x')) :
    σ.image Y t x = σ.image Y t' x' := by
  suffices H : ∀ p q, Relation.EqvGen (OpenStep T) p q →
      σ.image Y p.1 p.2 = σ.image Y q.1 q.2 from H _ _ h
  intro p q h
  induction h with
  | rel p q h =>
    obtain ⟨f, h1, h2, h3, h4⟩ := h
    rw [h1, h3, h4, σ.glue_neighbour Y h2, T.neighbourSide_side_false, T.gluingPerm_side_false]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Every point of a piece is straightened from a tetrahedron in it. -/
theorem exists_straight (p : Fin g × Bool) (X : Y.Piece p) :
    ∃ t x, σ.piece t = p ∧ σ.straight Y t x = X.1 := by
  have h := (Y.mem_body_iff p.1 X.1).1 X.2
  obtain ⟨m, hm, hmc⟩ := exists_admissible (σ.diag p) (fun i => (h i).1) fun i => (h i).2
  obtain ⟨k, hk⟩ := exists_support hm
  have hp : σ.piece (σ.octa.symm (p, k)) = p := by simp [piece]
  have hk' : (σ.octa (σ.octa.symm (p, k))).2 = k := by simp
  obtain ⟨x, hx⟩ := σ.exists_straight_eq Y (σ.octa.symm (p, k)) (X := X.1) hm.1
    (fun n hn => by rw [hp, hk']; exact hk n hn) (fun i => by rw [hp]; exact hmc i)
  exact ⟨_, x, hp, hx⟩

theorem exists_image_eq (y : D.Punctured (0 : ConnectedComponents D.link → ℝ)) :
    ∃ t x, σ.image Y t x = y := by
  obtain ⟨p, X, rfl⟩ := Y.exists_glue_eq y
  obtain ⟨t, x, hp, hX⟩ := σ.exists_straight Y p X
  exact ⟨t, x, glue_congr Y hp _ _ hX⟩

/-- **The interior of the triangulation is the space of the model.** -/
theorem exists_homeomorph (hI : ∀ t a, T.ideal t a) :
    ∃ Ψ : InteriorSpace T ≃ₜ Y.Space,
      ∀ t x, Ψ (interiorPoint hI t x) = Y.toSpace (σ.image Y t x) := by
  choose pt xt hpt using exists_interiorPoint_eq hI
  set f : InteriorSpace T → Y.Space := fun y => Y.toSpace (σ.image Y (pt y) (xt y))
  have hf : ∀ t x, f (interiorPoint hI t x) = Y.toSpace (σ.image Y t x) := fun t x =>
    congrArg Y.toSpace (σ.image_eq_of_eqvGen Y ((interiorPoint_eq_iff hI).1 (hpt _)))
  have hinj : Function.Injective f := fun y y' h => by
    rw [← hpt y, ← hpt y']
    exact (interiorPoint_eq_iff hI).2 (σ.eqvGen_of_image_eq Y (Y.toSpace.injective h))
  have hsurj : Function.Surjective f := fun y => by
    obtain ⟨t, x, h⟩ := σ.exists_image_eq Y (Y.toSpace.symm y)
    exact ⟨interiorPoint hI t x, by rw [hf, h, Homeomorph.apply_symm_apply]⟩
  have hc : Continuous f := continuous_def.2 fun U hU => (isOpen_iff_interiorPoint hI).2 fun t => by
    have e : interiorPoint hI t ⁻¹' (f ⁻¹' U) = (fun x => Y.toSpace (σ.image Y t x)) ⁻¹' U := by
      ext x
      simp [hf]
    rw [e]
    exact hU.preimage (Y.toSpace.continuous.comp (σ.continuous_image Y t))
  have hclosed : IsClosedMap f := fun C hC => by
    rw [← Y.toSpace.isClosed_preimage, ← isOpen_compl_iff]
    refine Y.isOpen_of_preimage fun p => ?_
    have e : Y.glue p ⁻¹' (Y.toSpace ⁻¹' (f '' C))ᶜ =
        (⋃ t, Subtype.val ⁻¹' (σ.straight Y t ''
          (interiorPoint hI t ⁻¹' C ∩ {_x | σ.piece t = p})))ᶜ := by
      ext X
      simp only [mem_preimage, mem_compl_iff, mem_iUnion, not_iff_not]
      constructor
      · rintro ⟨y, hy, hyX⟩
        obtain ⟨t, x, hp, hX⟩ := σ.exists_straight Y p X
        refine ⟨t, x, ⟨?_, hp⟩, hX⟩
        show interiorPoint hI t x ∈ C
        rw [show interiorPoint hI t x = y from hinj ?_]
        · exact hy
        · rw [hf, hyX]
          exact congrArg Y.toSpace (glue_congr Y hp _ _ hX)
      · rintro ⟨t, x, ⟨hx, hp⟩, hX⟩
        exact ⟨_, hx, (hf t x).trans (congrArg Y.toSpace (glue_congr Y hp _ _ hX))⟩
    rw [e, isOpen_compl_iff]
    refine isClosed_iUnion_of_finite fun t => IsClosed.preimage continuous_subtype_val
      ((σ.isClosedEmbedding_straight Y t).isClosedMap _ ?_)
    exact (hC.preimage (continuous_interiorPoint hI t)).inter isClosed_const
  exact ⟨(Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hc hclosed, hf⟩

end SplittingData

end TuraevViro.IdealDeveloping

namespace FundamentalShadowLink

open TuraevViro TuraevViro.IdealDeveloping

variable {g : ℕ} {D : FundamentalShadowLink g} {M : Type*} [TopologicalSpace M]
  {T : GluedTetrahedra M} {z : T.Tet → ℂ}

/-- **An octahedral splitting has a development** onto a complete structure of finite volume. -/
theorem exists_isDevelopment_of_isOctahedralSplitting (h : D.IsOctahedralSplitting T z) :
    ∃ (F : FittedDecoration T z) (S : Hyperbolic.CompleteStructure (InteriorSpace T))
      (G : T.Tet → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace),
      S.volume < ⊤ ∧ IsDevelopment h.1.1 F S G := by
  obtain ⟨σ⟩ := nonempty_splittingData D T z h
  obtain ⟨Y⟩ := D.eventually_nonempty_blockModel.self_of_nhds
  obtain ⟨S₀, K, hvol, hK⟩ := Y.exists_piecePlacement
  obtain ⟨Ψ, hΨ⟩ := σ.exists_homeomorph Y h.1.1
  obtain ⟨F, hF⟩ := σ.exists_fittedDecoration Y
  choose H hH using σ.exists_isometry_vec Y hF
  have hstr : ∀ t x, H t (straighten (F.isDecoration t) x) = σ.straight Y t x := fun t x => by
    rw [straighten_map (π := 1) (F.isDecoration t) (σ.isDecoration Y t) fun a _ => by
      simpa using hH t a]
    rfl
  have hG : IsPlacement h.1.1 F (S₀.transport Ψ) fun t => K (σ.piece t) * H t := fun t x => by
    show Ψ.symm (S₀.proj ((K (σ.piece t) * H t) (straighten (F.isDecoration t) x))) = _
    rw [IsometryEquiv.mul_apply, hstr, hK (σ.piece t) ⟨_, σ.straight_mem_body Y t x⟩,
      Homeomorph.symm_apply_eq, hΨ]
    rfl
  obtain ⟨S, G, hS, hD⟩ := hG.exists_development h.1.2
  refine ⟨F, S, G, ?_, hD⟩
  rw [hS, Hyperbolic.CompleteStructure.transport_volume]
  exact hvol

/-- **An octahedral splitting carries a complete hyperbolic structure of finite volume**: its
shapes are complete and develop with the holonomy of the structure. -/
theorem exists_developingHolonomy_of_isOctahedralSplitting (h : D.IsOctahedralSplitting T z) :
    T.IsCompleteShape z ∧
      ∃ (S : Hyperbolic.CompleteStructure ↥(⋃ h, T.cuspTorus h)ᶜ)
        (x₀ : ↥(⋃ h, T.cuspTorus h)ᶜ)
        (ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
        S.volume < ⊤ ∧
        S.IsHolonomy
          (ρ.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x₀)) ∧
        T.HasDevelopingHolonomy z ρ := by
  obtain ⟨F, S, G, hvol, hD⟩ := exists_isDevelopment_of_isOctahedralSplitting h
  obtain ⟨x₀, ρ, hρ, hdev⟩ := hD.exists_hasDevelopingHolonomy h.1.2
  exact ⟨hD.isCompleteShape h.1, S, x₀, ρ, hvol, hρ, hdev⟩

end FundamentalShadowLink
