/-
Rouquier's category `B` and the quiver Hecke algebras: the comparison of the arrows of `B` with
the corners of `R(ν)` preserves the degree.
-/
import Canon.Lemmas.KacMoody.HalfKLRCorner
import Canon.Lemmas.KacMoody.HalfHomogeneous
import Canon.Lemmas.KLR.Spanning

/-!
# The arrows of `B` of a given degree

The comparison `KacMoody.homKLR` of the arrows of Rouquier's category `B` between two words with
the letters of `ν` with the quiver Hecke algebra `R(ν)` sends the arrows of degree `n`, for the
degrees `KacMoody.halfDeg c` of a form `c`, onto the elements of degree `n` of the corner
`1_y R(ν) 1_x` (`KacMoody.homKLR_mem_grading`, `KacMoody.mem_halfDegree_of_homKLR_mem_grading`,
`KacMoody.map_homKLR_halfDegree`).

When every dot has positive degree, the arrows of `B` of a given degree between two words
therefore form a finitely generated module, which is zero in low degrees
(`KacMoody.exists_halfDegree_eq_bot_and_fg`). This is the form in which the spanning set
`KLRAlgebra.span_crossWords_mul_dotWord` of `R(ν)` is used for the 2-morphisms between products
of the `E_i` in the Kac–Moody 2-categories.
-/

universe u w

open PresentedBicategory

namespace KacMoody

open KLRAlgebra

variable {I : Type u} {k : Type w} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}
  {ν : Multiset I} (c : I → I → ℤ)

variable (Q) in
/-- The arrows of `B` from the word `x` to the word `y` that are homogeneous of degree `n`, for
the degrees `KacMoody.halfDeg c` of the dots and the crossings. -/
abbrev halfDegree (x y : List I) (n : ℤ) : Submodule k (HalfHom Q x y) :=
  Hom₂.degree (halfDeg c) (fun _ x y => halfRel k Q x y) () x y n

/-- The idempotent of a word has degree zero. -/
theorem wordIdem_mem_grading (w : List I) : wordIdem Q ν w ∈ grading c Q ν 0 := by
  by_cases h : (w : Multiset I) = ν
  · rw [wordIdem_of_eq h]
    exact idem_mem_grading c Q ν _
  · rw [wordIdem_of_ne h]
    exact zero_mem _

/-- The element of `R(ν)` of a layer of a diagram of `B` is homogeneous of the degree of its
generator. -/
theorem layerKLR_mem_grading (l : Layer I (HalfGen I)) :
    layerKLR Q ν l ∈ grading c Q ν (halfDeg c l.2.1) := by
  obtain ⟨u, ⟨s, (_ | t)⟩, v⟩ := l
  · by_cases h : ((u ++ s :: v : List I) : Multiset I) = ν
    · have hb : u.length < Multiset.card ν := by rw [card_of_word h]; simp
      rw [layerKLR_dot h rfl ⟨u.length, hb⟩ rfl]
      have h1 := dot_mem_grading c Q ν ⟨u.length, hb⟩ (Seq.ofWord _ h)
      rwa [Seq.ofWord_apply h rfl ⟨u.length, hb⟩ rfl] at h1
    · rw [layerKLR_dot_of_ne h]
      exact zero_mem _
  · by_cases h : ((u ++ s :: t :: v : List I) : Multiset I) = ν
    · have ha := length_lt_card_sub_one h
      rw [layerKLR_cross h rfl ⟨u.length, ha⟩ rfl]
      have h1 := cross_mem_grading c Q ν ⟨u.length, ha⟩ (Seq.ofWord _ h)
      rwa [Seq.ofWord_lo h ⟨u.length, ha⟩ rfl, Seq.ofWord_hi h ⟨u.length, ha⟩ rfl] at h1
    · rw [layerKLR_cross_of_ne h]
      exact zero_mem _

/-- The element of `R(ν)` of a homogeneous span of diagrams of `B` is homogeneous of the same
degree. -/
theorem diagKLR_mem_grading {m : PreCell k I (HalfGen I)} {n : ℤ}
    (hm : m ∈ PreCell.homogeneousPart k (halfDeg c) n) : diagKLR Q ν m ∈ grading c Q ν n := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, rfl, rfl⟩ := hm
    induction d with
    | nil =>
      rw [List.map_nil, List.prod_nil, diagKLR_one, layersDeg_nil]
      exact one_mem_grading c Q ν
    | cons l d ih =>
      rw [List.map_cons, List.prod_cons, diagKLR_mul, diagKLR_ι, layersDeg_cons, add_comm]
      exact mul_mem_grading c Q ν ih (layerKLR_mem_grading c l)
  | zero =>
    rw [diagKLR_zero]
    exact zero_mem _
  | add m m' _ _ ih ih' =>
    rw [diagKLR_add]
    exact add_mem ih ih'
  | smul r m _ ih =>
    rw [diagKLR_smul]
    exact Submodule.smul_mem _ r ih

/-- The comparison of the arrows of `B` with `R(ν)` sends an arrow of degree `n` to an element
of degree `n`. -/
theorem homKLR_mem_grading {x y : List I} {η : HalfHom Q x y} {n : ℤ}
    (hη : η ∈ halfDegree Q c x y n) :
    homKLR Q ν x y η ∈ grading c Q ν n := by
  obtain ⟨m, hm, hmn, rfl⟩ := Hom₂.mem_degree_iff.1 hη
  rw [homKLR_mk, ← zero_add n]
  exact mul_mem_grading c Q ν (wordIdem_mem_grading c y) (diagKLR_mem_grading c hmn)

/-- The element of `R(ν)` of an arrow of `B` from the word `x` is unchanged by the product with
the idempotent of `x` on the right. -/
theorem homKLR_mul_wordIdem {x y : List I} (η : HalfHom Q x y) :
    homKLR Q ν x y η * wordIdem Q ν x = homKLR Q ν x y η := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk η
  rw [homKLR_mk, wordIdem_mul_diagKLR hm, mul_assoc, wordIdem_mul_self]

/-- A diagram of `B` joins two words with the same letters. -/
theorem coe_eq_of_isDiag {y z : List I} {d : List (Layer I (HalfGen I))}
    (hd : IsDiag (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () y z d) : (z : Multiset I) = y := by
  induction d generalizing y with
  | nil =>
    rw [isDiag_nil_iff] at hd
    rw [hd]
  | cons l d ih =>
    obtain ⟨-, -, rfl, h4⟩ := hd
    exact (ih h4).trans (coe_cod_eq l)

/-- There is no nonzero arrow of `B` between two words with different letters. -/
theorem halfHom_eq_zero_of_ne {x y : List I} (h : (y : Multiset I) ≠ x) (η : HalfHom Q x y) :
    η = 0 := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk η
  have h0 : m = 0 := by
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨d, hd, rfl⟩ := hm
      exact absurd (coe_eq_of_isDiag hd) h
    | zero => rfl
    | add m m' _ _ ih ih' => rw [ih, ih', add_zero]
    | smul r m _ ih => rw [ih, smul_zero]
  subst h0
  exact Hom₂.mk_zero

section Converse

variable [Fact (IsHomogeneous c Q)]

/-- The comparison of the arrows of `B` with `R(ν)` commutes with the homogeneous
components. -/
theorem homKLR_proj (hc : ∀ s t, c s t = c t s) {x y : List I} (η : HalfHom Q x y) (j : ℤ) :
    homKLR Q ν x y (Hom₂.proj (halfDeg c)
        (fun _ x y _ hρ _ => halfRel_homogeneous c hc Fact.out x y hρ) () x y j η) =
      (DirectSum.decompose (grading c Q ν) (homKLR Q ν x y η) j : KLRAlgebra Q ν) := by
  have hη : η ∈ ⨆ n, halfDegree Q c x y n := by
    rw [Hom₂.iSup_degree]
    exact Submodule.mem_top
  induction hη using Submodule.iSup_induction' with
  | mem n η hη =>
    rw [Hom₂.proj_of_mem_degree _ hη]
    split_ifs with h
    · subst h
      rw [DirectSum.decompose_of_mem_same _ (homKLR_mem_grading c hη)]
    · rw [map_zero, DirectSum.decompose_of_mem_ne _ (homKLR_mem_grading c hη) (Ne.symm h)]
  | zero => simp
  | add η θ _ _ ih ih' =>
    rw [map_add, map_add, map_add, DirectSum.decompose_add, DirectSum.add_apply,
      Submodule.coe_add, ih, ih']

/-- The homogeneous component of degree `n` of an arrow of `B` has degree `n`. -/
theorem proj_mem_halfDegree (hc : ∀ s t, c s t = c t s) {x y : List I} (η : HalfHom Q x y)
    (n : ℤ) :
    Hom₂.proj (halfDeg c) (fun _ x y _ hρ _ => halfRel_homogeneous c hc Fact.out x y hρ) () x y
      n η ∈ halfDegree Q c x y n := by
  have hη : η ∈ ⨆ n, halfDegree Q c x y n := by
    rw [Hom₂.iSup_degree]
    exact Submodule.mem_top
  induction hη using Submodule.iSup_induction' with
  | mem m η hη =>
    rw [Hom₂.proj_of_mem_degree _ hη]
    split_ifs with h
    · exact h ▸ hη
    · exact zero_mem _
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add η θ _ _ ih ih' =>
    rw [map_add]
    exact add_mem ih ih'

/-- An arrow of `B` between two words with the letters of `ν` whose element of `R(ν)` has degree
`n` has degree `n`. -/
theorem mem_halfDegree_of_homKLR_mem_grading (hc : ∀ s t, c s t = c t s) {x y : List I}
    (hx : (x : Multiset I) = ν) (hy : (y : Multiset I) = ν) {η : HalfHom Q x y} {n : ℤ}
    (h : homKLR Q ν x y η ∈ grading c Q ν n) :
    η ∈ halfDegree Q c x y n := by
  have h1 := homKLR_proj (ν := ν) c hc η n
  rw [DirectSum.decompose_of_mem_same _ h] at h1
  rw [← homKLR_injective hx hy h1]
  exact proj_mem_halfDegree c hc η n

/-- The comparison of the arrows of `B` with `R(ν)` sends the arrows of degree `n` from the word
`x` to the word `y` onto the elements `1_y r 1_x` with `r` of degree `n`. -/
theorem map_homKLR_halfDegree (hc : ∀ s t, c s t = c t s) {x y : List I}
    (hx : (x : Multiset I) = ν) (hy : (y : Multiset I) = ν) (n : ℤ) :
    (halfDegree Q c x y n).map (homKLR Q ν x y) =
      (grading c Q ν n).map (LinearMap.mulLeft k (wordIdem Q ν y) ∘ₗ
        LinearMap.mulRight k (wordIdem Q ν x)) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨η, hη, rfl⟩
    refine ⟨homKLR Q ν x y η, homKLR_mem_grading c hη, ?_⟩
    change wordIdem Q ν y * (homKLR Q ν x y η * wordIdem Q ν x) = _
    rw [homKLR_mul_wordIdem, wordIdem_mul_homKLR]
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨η, hη⟩ := exists_homKLR_eq (Q := Q) hx hy r
    have e : (LinearMap.mulLeft k (wordIdem Q ν y) ∘ₗ
        LinearMap.mulRight k (wordIdem Q ν x)) r = homKLR Q ν x y η := by
      rw [hη, mul_assoc]
      rfl
    rw [e]
    refine ⟨η, mem_halfDegree_of_homKLR_mem_grading c hc hx hy ?_, rfl⟩
    rw [hη, ← zero_add n, ← add_zero (0 + n)]
    exact mul_mem_grading c Q ν (mul_mem_grading c Q ν (wordIdem_mem_grading c y) hr)
      (wordIdem_mem_grading c x)

/-- When every dot has positive degree, the arrows of `B` between two words vanish in low
degrees, and those of each degree form a finitely generated module. -/
theorem exists_halfDegree_eq_bot_and_fg (hc : ∀ s t, c s t = c t s)
    (hpos : ∀ i, 0 < c i i) (x y : List I) :
    ∃ D : ℤ,
      (∀ n < D, halfDegree Q c x y n = ⊥) ∧
        ∀ n, (halfDegree Q c x y n).FG := by
  by_cases hy : (y : Multiset I) = x
  · obtain ⟨D, hD, hfin⟩ := exists_grading_eq_bot_and_finite Q (ν := (x : Multiset I)) c
      fun i _ => hpos i
    have hinj := homKLR_injective (Q := Q) (ν := (x : Multiset I)) rfl hy
    refine ⟨D, fun n hn => ?_, fun n => ?_⟩
    · refine (Submodule.eq_bot_iff _).2 fun η hη => hinj ?_
      have h1 := homKLR_mem_grading (ν := (x : Multiset I)) c hη
      rw [hD n hn, Submodule.mem_bot] at h1
      rw [h1, map_zero]
    · refine Submodule.fg_of_fg_map_injective _ hinj ?_
      rw [map_homKLR_halfDegree c hc rfl hy n]
      exact Submodule.FG.map _ ((Module.Finite.iff_fg).1 (hfin n))
  · refine ⟨0, fun n _ => ?_, fun n => ?_⟩
    · exact (Submodule.eq_bot_iff _).2 fun η _ => halfHom_eq_zero_of_ne hy η
    · have : halfDegree Q c x y n = ⊥ :=
        (Submodule.eq_bot_iff _).2 fun η _ => halfHom_eq_zero_of_ne hy η
      rw [this]
      exact Submodule.fg_bot

end Converse

end KacMoody
