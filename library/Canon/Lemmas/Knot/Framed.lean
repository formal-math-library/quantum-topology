/-
Lemmas on the framed links of `Canon.Knot.Framed`: framed isotopy and framed equivalence are
equivalence relations, they forget to isotopy and equivalence of links, and a deformation of the
normal field on a fixed link is a framed isotopy.
-/
import Canon.Knot.Framed
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Analysis.PlaneFamily

/-!
# Isotopy of framed links

## Main results

* `Knot.FramedLink.isotopic_equivalence`, `Knot.FramedLink.equivalent_equivalence`: framed isotopy
  and framed equivalence are equivalence relations.
* `Knot.FramedLink.IsotopicB.toLink`, `Knot.FramedLink.Equivalent.toLink`: forgetting the field
  turns a framed isotopy into an isotopy of links.
* `Knot.FramedLink.isotopic_of_family`: a jointly smooth family of curves and fields whose
  members over `[0, 1]` are framed links gives a framed isotopy.
* `Knot.FramedLink.isotopic_of_framing_segment`: two fields on one link are framed isotopic as
  soon as no convex combination of them is tangent.
* `Knot.FramedLink.isotopic_add_tangent`: adding a tangent field to the field of a framed link
  stays in the framed isotopy class.
-/

open scoped Manifold ContDiff

namespace Knot

namespace FramedLink

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-! ### Components, constructors and relabelling -/

/-- Two framed links with the same components and the same fields are equal. -/
theorem ext' {L L' : FramedLink F n} (h : ∀ i t, L.toFun i t = L'.toFun i t)
    (hf : ∀ i t, L.framing i t = L'.framing i t) : L = L' := by
  rcases L with ⟨⟨f, h1, h2, h3, h4⟩, v, h5, h6, h7⟩
  rcases L' with ⟨⟨f', h1', h2', h3', h4'⟩, v', h5', h6', h7'⟩
  have e1 : f = f' := funext fun i => funext fun t => h i t
  have e2 : v = v' := funext fun i => funext fun t => hf i t
  subst e1
  subst e2
  rfl

/-- The field along each component of a framed link is smooth. -/
theorem contDiff_framing (L : FramedLink F n) (i : Fin n) : ContDiff ℝ ∞ (L.framing i) :=
  L.contDiff_framing' i

/-- The field along each component of a framed link has period `2π`. -/
theorem periodic_framing (L : FramedLink F n) (i : Fin n) :
    Function.Periodic (L.framing i) (2 * Real.pi) :=
  L.periodic_framing' i

/-- The field of a framed link is nowhere a multiple of the velocity. -/
theorem not_tangent (L : FramedLink F n) (i : Fin n) (t c : ℝ) :
    L.framing i t ≠ c • deriv (L.toFun i) t :=
  L.not_tangent' i t c

/-- The field of a framed link vanishes nowhere. -/
theorem framing_ne_zero (L : FramedLink F n) (i : Fin n) (t : ℝ) : L.framing i t ≠ 0 := by
  have h := L.not_tangent i t 0
  simpa using h

/-- A framed link in a real normed space from a family of curves that form a link and a family of
smooth periodic nowhere tangent fields along them. -/
noncomputable def ofContDiff (γ v : Fin n → ℝ → F) (hγ : ∀ i, ContDiff ℝ ∞ (γ i))
    (hper : ∀ i, Function.Periodic (γ i) (2 * Real.pi)) (hderiv : ∀ i t, deriv (γ i) t ≠ 0)
    (hinj : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) (hvper : ∀ i, Function.Periodic (v i) (2 * Real.pi))
    (hnt : ∀ i t (c : ℝ), v i t ≠ c • deriv (γ i) t) : FramedLink F n where
  toLink := Link.ofContDiff γ hγ hper hderiv hinj
  framing := v
  contDiff_framing' := hv
  periodic_framing' := hvper
  not_tangent' := hnt

@[simp] theorem ofContDiff_toFun (γ v : Fin n → ℝ → F) (hγ : ∀ i, ContDiff ℝ ∞ (γ i))
    (hper : ∀ i, Function.Periodic (γ i) (2 * Real.pi)) (hderiv : ∀ i t, deriv (γ i) t ≠ 0)
    (hinj : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) (hvper : ∀ i, Function.Periodic (v i) (2 * Real.pi))
    (hnt : ∀ i t (c : ℝ), v i t ≠ c • deriv (γ i) t) :
    (ofContDiff γ v hγ hper hderiv hinj hv hvper hnt).toFun = γ := rfl

@[simp] theorem ofContDiff_framing (γ v : Fin n → ℝ → F) (hγ : ∀ i, ContDiff ℝ ∞ (γ i))
    (hper : ∀ i, Function.Periodic (γ i) (2 * Real.pi)) (hderiv : ∀ i t, deriv (γ i) t ≠ 0)
    (hinj : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) (hvper : ∀ i, Function.Periodic (v i) (2 * Real.pi))
    (hnt : ∀ i t (c : ℝ), v i t ≠ c • deriv (γ i) t) :
    (ofContDiff γ v hγ hper hderiv hinj hv hvper hnt).framing = v := rfl

/-- A link with a new field: the framed link with the curves of `L` and the field `v`. -/
noncomputable def withFraming (L : Link 𝓘(ℝ, F) F n) (v : Fin n → ℝ → F)
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) (hvper : ∀ i, Function.Periodic (v i) (2 * Real.pi))
    (hnt : ∀ i t (c : ℝ), v i t ≠ c • deriv (L i) t) : FramedLink F n where
  toLink := L
  framing := v
  contDiff_framing' := hv
  periodic_framing' := hvper
  not_tangent' := hnt

@[simp] theorem withFraming_toLink (L : Link 𝓘(ℝ, F) F n) (v : Fin n → ℝ → F)
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) (hvper : ∀ i, Function.Periodic (v i) (2 * Real.pi))
    (hnt : ∀ i t (c : ℝ), v i t ≠ c • deriv (L i) t) :
    (withFraming L v hv hvper hnt).toLink = L := rfl

@[simp] theorem withFraming_framing (L : Link 𝓘(ℝ, F) F n) (v : Fin n → ℝ → F)
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) (hvper : ∀ i, Function.Periodic (v i) (2 * Real.pi))
    (hnt : ∀ i t (c : ℝ), v i t ≠ c • deriv (L i) t) :
    (withFraming L v hv hvper hnt).framing = v := rfl

/-- The framed link `L` with its components relabelled by a permutation `σ`: the `j`-th component
of `L.reindex σ` is the `σ j`-th component of `L`, with its field. -/
noncomputable def reindex (L : FramedLink F n) (σ : Equiv.Perm (Fin n)) : FramedLink F n where
  toLink := L.toLink.reindex σ
  framing j := L.framing (σ j)
  contDiff_framing' j := L.contDiff_framing (σ j)
  periodic_framing' j := L.periodic_framing (σ j)
  not_tangent' j t c := L.not_tangent (σ j) t c

/-- The curves of a relabelled framed link. -/
@[simp] theorem reindex_toFun (L : FramedLink F n) (σ : Equiv.Perm (Fin n)) (j : Fin n) (t : ℝ) :
    (L.reindex σ).toFun j t = L.toFun (σ j) t := rfl

/-- The field of a relabelled framed link. -/
@[simp] theorem reindex_framing (L : FramedLink F n) (σ : Equiv.Perm (Fin n)) (j : Fin n)
    (t : ℝ) : (L.reindex σ).framing j t = L.framing (σ j) t := rfl

/-- The link under a relabelled framed link is the relabelled link. -/
@[simp] theorem reindex_toLink (L : FramedLink F n) (σ : Equiv.Perm (Fin n)) :
    (L.reindex σ).toLink = L.toLink.reindex σ := rfl

/-- Relabelling by the identity changes nothing. -/
@[simp] theorem reindex_one (L : FramedLink F n) : L.reindex 1 = L := rfl

/-- Two relabellings compose. -/
theorem reindex_reindex (L : FramedLink F n) (σ τ : Equiv.Perm (Fin n)) :
    (L.reindex σ).reindex τ = L.reindex (σ * τ) := rfl

/-- Two framed links are equivalent exactly when a relabelling of the first is isotopic to the
second. -/
theorem equivalent_iff {L L' : FramedLink F n} :
    L.Equivalent L' ↔ ∃ σ : Equiv.Perm (Fin n), (L.reindex σ).IsotopicB L' := by
  constructor
  · rintro ⟨σ, K, h1, h2, h3⟩
    have hK : K = L.reindex σ := ext' h1 h2
    exact ⟨σ, hK ▸ h3⟩
  · rintro ⟨σ, h⟩
    exact ⟨σ, L.reindex σ, fun _ _ => rfl, fun _ _ => rfl, h⟩

/-! ### The blackboard framing -/

/-- The link `L` with the blackboard framing of its projection along the vector `e`: the field is
constant, equal to `e` at every point.  It is defined when no tangent line of `L` is parallel to
`e`, which is to say that the projection of `L` along `e` has nowhere vanishing velocity. -/
noncomputable def blackboard (L : Link 𝓘(ℝ, F) F n) (e : F)
    (h : ∀ i t (c : ℝ), e ≠ c • deriv (L i) t) : FramedLink F n where
  toLink := L
  framing _ _ := e
  contDiff_framing' _ := contDiff_const
  periodic_framing' _ _ := rfl
  not_tangent' i t c := h i t c

/-- The link under a blackboard framed link. -/
@[simp] theorem blackboard_toLink (L : Link 𝓘(ℝ, F) F n) (e : F)
    (h : ∀ i t (c : ℝ), e ≠ c • deriv (L i) t) : (blackboard L e h).toLink = L := rfl

/-- The field of a blackboard framed link is constant. -/
@[simp] theorem blackboard_framing (L : Link 𝓘(ℝ, F) F n) (e : F)
    (h : ∀ i t (c : ℝ), e ≠ c • deriv (L i) t) (i : Fin n) (t : ℝ) :
    (blackboard L e h).framing i t = e := rfl

/-- The framed link over a link in `ℝ³` with the constant field `(0, 0, 1)` carries the blackboard
framing. -/
theorem isBlackboard_blackboard
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (h : ∀ i t (c : ℝ), EuclideanSpace.single 2 (1 : ℝ) ≠ c • deriv (L i) t) :
    (blackboard L (EuclideanSpace.single 2 1) h).IsBlackboard :=
  fun _ _ => rfl

/-- If a framed link carries the blackboard framing, no tangent line of the link is parallel to
the third coordinate axis. -/
theorem IsBlackboard.not_tangent {L : FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsBlackboard) (i : Fin n) (t c : ℝ) :
    EuclideanSpace.single 2 (1 : ℝ) ≠ c • deriv (L.toFun i) t := by
  rw [← h i t]
  exact L.not_tangent i t c

/-- A framed link that carries the blackboard framing is the blackboard framed link of its
underlying link. -/
theorem IsBlackboard.eq_blackboard {L : FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsBlackboard) : L = blackboard L.toLink (EuclideanSpace.single 2 1) h.not_tangent :=
  ext' (fun _ _ => rfl) fun i t => h i t

/-- Two framed links over the same link that both carry the blackboard framing are equal. -/
theorem IsBlackboard.eq {L L' : FramedLink (EuclideanSpace ℝ (Fin 3)) n} (h : L.IsBlackboard)
    (h' : L'.IsBlackboard) (hL : L.toLink = L'.toLink) : L = L' :=
  ext' (fun i t => by rw [hL]) fun i t => by rw [h i t, h' i t]

/-! ### Smooth families of framed links -/

/-- A smooth family of framed links: the curves and the fields are jointly smooth in the
parameter of the family and the parameter of the circles. -/
def IsSmoothFamily (G : ℝ → FramedLink F n) : Prop :=
  (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (G p.1).toFun i p.2) ∧
    ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (G p.1).framing i p.2

/-- Two framed links are isotopic exactly when a smooth family of framed links joins them. -/
theorem isotopic_iff {L L' : FramedLink F n} :
    L.IsotopicB L' ↔ ∃ G : ℝ → FramedLink F n, IsSmoothFamily G ∧ G 0 = L ∧ G 1 = L' :=
  ⟨fun ⟨G, h1, h2, h3, h4⟩ => ⟨G, ⟨h1, h2⟩, h3, h4⟩,
    fun ⟨G, ⟨h1, h2⟩, h3, h4⟩ => ⟨G, h1, h2, h3, h4⟩⟩

/-- The constant family is smooth. -/
theorem isSmoothFamily_const (L : FramedLink F n) : IsSmoothFamily fun _ : ℝ => L :=
  ⟨fun i => (L.toLink.contDiff i).comp contDiff_snd,
    fun i => (L.contDiff_framing i).comp contDiff_snd⟩

/-- A smooth family of framed links reparametrised by a smooth function is a smooth family. -/
theorem IsSmoothFamily.comp {G : ℝ → FramedLink F n} (hG : IsSmoothFamily G) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) : IsSmoothFamily fun u => G (φ u) := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (φ p.1, p.2) :=
    (hφ.comp contDiff_fst).prodMk contDiff_snd
  exact ⟨fun i => (hG.1 i).comp h, fun i => (hG.2 i).comp h⟩

/-- Two smooth families of framed links that agree on an open interval of parameters glue to a
smooth family: the first is used below `b`, the second from `b` on, where `a < b < c` and the
families agree on `(a, c)`. -/
theorem IsSmoothFamily.glue {G G' : ℝ → FramedLink F n} (hG : IsSmoothFamily G)
    (hG' : IsSmoothFamily G') {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (h : ∀ u, a < u → u < c → G u = G' u) :
    IsSmoothFamily fun u => if u < b then G u else G' u := by
  constructor
  · intro i
    have key := contDiff_ite_fst_lt (hG.1 i) (hG'.1 i) hab hbc
      (fun p h1 h2 => by simp only [h p.1 h1 h2])
    have heq : (fun p : ℝ × ℝ => (if p.1 < b then G p.1 else G' p.1).toFun i p.2) =
        fun p : ℝ × ℝ => if p.1 < b then (G p.1).toFun i p.2 else (G' p.1).toFun i p.2 := by
      funext p
      split_ifs <;> rfl
    rw [heq]
    exact key
  · intro i
    have key := contDiff_ite_fst_lt (hG.2 i) (hG'.2 i) hab hbc
      (fun p h1 h2 => by simp only [h p.1 h1 h2])
    have heq : (fun p : ℝ × ℝ => (if p.1 < b then G p.1 else G' p.1).framing i p.2) =
        fun p : ℝ × ℝ => if p.1 < b then (G p.1).framing i p.2 else (G' p.1).framing i p.2 := by
      funext p
      split_ifs <;> rfl
    rw [heq]
    exact key

/-- Relabelling the components of a smooth family of framed links gives a smooth family. -/
theorem IsSmoothFamily.reindex {G : ℝ → FramedLink F n} (hG : IsSmoothFamily G)
    (σ : Equiv.Perm (Fin n)) : IsSmoothFamily fun u => (G u).reindex σ :=
  ⟨fun j => hG.1 (σ j), fun j => hG.2 (σ j)⟩

/-- The links under a smooth family of framed links form a smooth family of links. -/
theorem IsSmoothFamily.toLink {G : ℝ → FramedLink F n} (hG : IsSmoothFamily G) :
    Link.IsSmoothFamily fun u => (G u).toLink := fun i =>
  Link.contMDiff_prod_iff_contDiff.2 (hG.1 i)

/-! ### Framed isotopy is an equivalence relation -/

/-- Framed isotopy is reflexive. -/
theorem IsotopicB.refl (L : FramedLink F n) : L.IsotopicB L :=
  isotopic_iff.2 ⟨fun _ => L, isSmoothFamily_const L, rfl, rfl⟩

/-- Equal framed links are isotopic. -/
theorem IsotopicB.of_eq {L L' : FramedLink F n} (h : L = L') : L.IsotopicB L' :=
  h ▸ IsotopicB.refl L

/-- Framed isotopy is symmetric. -/
theorem IsotopicB.symm {L L' : FramedLink F n} (h : L.IsotopicB L') : L'.IsotopicB L := by
  obtain ⟨G, hG, h0, h1⟩ := isotopic_iff.1 h
  refine isotopic_iff.2 ⟨fun u => G (1 - u),
    IsSmoothFamily.comp hG (φ := fun u => 1 - u) (contDiff_const.sub contDiff_id), ?_, ?_⟩
  · simpa using h1
  · simpa using h0

/-- Framed isotopy is transitive: two isotopies, slowed down near their ends by a smooth
transition function, are run one after the other. -/
theorem IsotopicB.trans {L L' L'' : FramedLink F n} (h : L.IsotopicB L') (h' : L'.IsotopicB L'') :
    L.IsotopicB L'' := by
  obtain ⟨G, hG, hG0, hG1⟩ := isotopic_iff.1 h
  obtain ⟨G', hG', hG'0, hG'1⟩ := isotopic_iff.1 h'
  have hA : IsSmoothFamily fun u => G (Real.smoothTransition (3 * u)) :=
    IsSmoothFamily.comp hG (φ := fun u => Real.smoothTransition (3 * u))
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))
  have hB : IsSmoothFamily fun u => G' (Real.smoothTransition (3 * u - 2)) :=
    IsSmoothFamily.comp hG' (φ := fun u => Real.smoothTransition (3 * u - 2))
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  refine isotopic_iff.2 ⟨fun u => if u < 1 / 2 then G (Real.smoothTransition (3 * u))
      else G' (Real.smoothTransition (3 * u - 2)),
    IsSmoothFamily.glue hA hB (a := 1 / 3) (b := 1 / 2) (c := 2 / 3) (by norm_num) (by norm_num)
      ?_, ?_, ?_⟩
  · intro u hu hu'
    have h1 : Real.smoothTransition (3 * u) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    have h2 : Real.smoothTransition (3 * u - 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [h1, h2, hG1, hG'0]
  · simp [hG0]
  · have h1 : ¬ ((1 : ℝ) < 1 / 2) := by norm_num
    have h2 : Real.smoothTransition (3 * 1 - 2) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    simp only [h1, if_false, h2, hG'1]

/-- Framed isotopy is an equivalence relation on the framed links with `n` components. -/
theorem isotopic_equivalence : Equivalence (IsotopicB (F := F) (n := n)) :=
  ⟨IsotopicB.refl, IsotopicB.symm, IsotopicB.trans⟩

/-- A smooth family of framed links over any interval of parameters gives a framed isotopy
between its members at the two ends. -/
theorem isotopic_of_isSmoothFamily {G : ℝ → FramedLink F n} (hG : IsSmoothFamily G) (a b : ℝ) :
    (G a).IsotopicB (G b) := by
  refine isotopic_iff.2 ⟨fun u => G (a + u * (b - a)),
    IsSmoothFamily.comp hG (φ := fun u => a + u * (b - a))
      (contDiff_const.add (contDiff_id.mul contDiff_const)), ?_, ?_⟩
  · simp
  · simp

/-- Forgetting the fields of a framed isotopy leaves an isotopy of links. -/
theorem IsotopicB.toLink {L L' : FramedLink F n} (h : L.IsotopicB L') :
    L.toLink.IsotopicB L'.toLink := by
  obtain ⟨G, hG, rfl, rfl⟩ := isotopic_iff.1 h
  exact ⟨fun u => (G u).toLink, hG.toLink, rfl, rfl⟩

/-- Isotopic framed links stay isotopic after the same relabelling of their components. -/
theorem IsotopicB.reindex {L L' : FramedLink F n} (h : L.IsotopicB L') (σ : Equiv.Perm (Fin n)) :
    (L.reindex σ).IsotopicB (L'.reindex σ) := by
  obtain ⟨G, hG, rfl, rfl⟩ := isotopic_iff.1 h
  exact isotopic_iff.2 ⟨fun u => (G u).reindex σ, hG.reindex σ, rfl, rfl⟩

/-- Any two framed links without components are equal, hence isotopic. -/
theorem isotopic_of_zero (L L' : FramedLink F 0) : L.IsotopicB L' :=
  IsotopicB.of_eq (ext' (fun i => i.elim0) fun i => i.elim0)

/-! ### Equivalence of framed oriented links -/

/-- Isotopic framed links are equivalent. -/
theorem IsotopicB.equivalent {L L' : FramedLink F n} (h : L.IsotopicB L') : L.Equivalent L' :=
  equivalent_iff.2 ⟨1, h⟩

/-- Framed equivalence is reflexive. -/
theorem Equivalent.refl (L : FramedLink F n) : L.Equivalent L := (IsotopicB.refl L).equivalent

/-- A framed link is equivalent to each of its relabellings. -/
theorem equivalent_reindex (L : FramedLink F n) (σ : Equiv.Perm (Fin n)) :
    L.Equivalent (L.reindex σ) := equivalent_iff.2 ⟨σ, IsotopicB.refl _⟩

/-- Framed equivalence is symmetric. -/
theorem Equivalent.symm {L L' : FramedLink F n} (h : L.Equivalent L') : L'.Equivalent L := by
  obtain ⟨σ, hσ⟩ := equivalent_iff.1 h
  refine equivalent_iff.2 ⟨σ⁻¹, ?_⟩
  have h1 := (hσ.reindex σ⁻¹).symm
  rwa [reindex_reindex, mul_inv_cancel, reindex_one] at h1

/-- Framed equivalence is transitive. -/
theorem Equivalent.trans {L L' L'' : FramedLink F n} (h : L.Equivalent L')
    (h' : L'.Equivalent L'') : L.Equivalent L'' := by
  obtain ⟨σ, hσ⟩ := equivalent_iff.1 h
  obtain ⟨τ, hτ⟩ := equivalent_iff.1 h'
  refine equivalent_iff.2 ⟨σ * τ, ?_⟩
  have h1 := hσ.reindex τ
  rw [reindex_reindex] at h1
  exact h1.trans hτ

/-- Framed equivalence is an equivalence relation. -/
theorem equivalent_equivalence : Equivalence (Equivalent (F := F) (n := n)) :=
  ⟨Equivalent.refl, Equivalent.symm, Equivalent.trans⟩

/-- Forgetting the fields of equivalent framed links leaves equivalent oriented links. -/
theorem Equivalent.toLink {L L' : FramedLink F n} (h : L.Equivalent L') :
    L.toLink.Equivalent L'.toLink := by
  obtain ⟨σ, hσ⟩ := equivalent_iff.1 h
  exact ⟨σ, hσ.toLink⟩

/-- For framed knots, equivalence is framed isotopy. -/
theorem equivalent_iff_isotopic {K K' : FramedLink F 1} : K.Equivalent K' ↔ K.IsotopicB K' := by
  refine ⟨?_, IsotopicB.equivalent⟩
  intro h
  obtain ⟨σ, hσ⟩ := equivalent_iff.1 h
  have hσ1 : σ = 1 := Subsingleton.elim _ _
  rwa [hσ1, reindex_one] at hσ

/-! ### Framed isotopies from families of curves and fields -/

/-- A jointly smooth family of curves `Γ u` and fields `V u` whose members for `u` in `[0, 1]`
are framed links gives a framed isotopy from the member at `u = 0` to the member at `u = 1`.
Nothing is asked of the family outside `[0, 1]`. -/
theorem isotopic_of_family (L L' : FramedLink F n) (Γ V : ℝ → Fin n → ℝ → F)
    (hΓ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 i p.2)
    (hV : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => V p.1 i p.2)
    (hper : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i, Function.Periodic (Γ u i) (2 * Real.pi))
    (hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t, deriv (Γ u i) t ≠ 0)
    (hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i j s t, Γ u i s = Γ u j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hVper : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i, Function.Periodic (V u i) (2 * Real.pi))
    (hnt : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t (c : ℝ), V u i t ≠ c • deriv (Γ u i) t)
    (h0 : ∀ i t, Γ 0 i t = L.toFun i t) (h0' : ∀ i t, V 0 i t = L.framing i t)
    (h1 : ∀ i t, Γ 1 i t = L'.toFun i t) (h1' : ∀ i t, V 1 i t = L'.framing i t) :
    L.IsotopicB L' := by
  have hφ : ∀ u : ℝ, Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.smoothTransition p.1, p.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hjoint : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ (Real.smoothTransition p.1) i p.2 :=
    fun i => (hΓ i).comp hsm
  have hjointV : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => V (Real.smoothTransition p.1) i p.2 :=
    fun i => (hV i).comp hsm
  have hslice : ∀ u : ℝ, ContDiff ℝ ∞ fun t : ℝ => (u, t) := fun u =>
    contDiff_const.prodMk contDiff_id
  refine ⟨fun u => ofContDiff (Γ (Real.smoothTransition u)) (V (Real.smoothTransition u))
    (fun i => (hjoint i).comp (hslice u)) (hper _ (hφ u)) (hderiv _ (hφ u)) (hinj _ (hφ u))
    (fun i => (hjointV i).comp (hslice u)) (hVper _ (hφ u)) (hnt _ (hφ u)), ?_, ?_, ?_, ?_⟩
  · intro i
    exact hjoint i
  · intro i
    exact hjointV i
  · refine ext' (fun i t => ?_) fun i t => ?_
    · simp [Real.smoothTransition.zero, h0]
    · simp [Real.smoothTransition.zero, h0']
  · refine ext' (fun i t => ?_) fun i t => ?_
    · simp [Real.smoothTransition.one, h1]
    · simp [Real.smoothTransition.one, h1']

/-- Two fields on the same link that are joined by a jointly smooth family of periodic nowhere
tangent fields over `[0, 1]` give isotopic framed links. -/
theorem isotopic_of_framing_family (L L' : FramedLink F n)
    (hL : ∀ i t, L.toFun i t = L'.toFun i t) (V : ℝ → Fin n → ℝ → F)
    (hV : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => V p.1 i p.2)
    (hVper : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i, Function.Periodic (V u i) (2 * Real.pi))
    (hnt : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t (c : ℝ), V u i t ≠ c • deriv (L.toFun i) t)
    (h0' : ∀ i t, V 0 i t = L.framing i t) (h1' : ∀ i t, V 1 i t = L'.framing i t) :
    L.IsotopicB L' :=
  isotopic_of_family L L' (fun _ => L.toFun) V
    (fun i => (L.toLink.contDiff i).comp contDiff_snd) hV (fun _ _ i => L.toLink.periodic i)
    (fun _ _ i t => L.toLink.deriv_ne_zero i t) (fun _ _ _ _ _ _ h => L.toLink.injective h) hVper
    hnt (fun _ _ => rfl) h0' hL h1'

/-- Two fields on the same link give isotopic framed links as soon as no convex combination of
them is tangent to the link. -/
theorem isotopic_of_framing_segment (L L' : FramedLink F n)
    (hL : ∀ i t, L.toFun i t = L'.toFun i t)
    (h : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t (c : ℝ),
      (1 - u) • L.framing i t + u • L'.framing i t ≠ c • deriv (L.toFun i) t) :
    L.IsotopicB L' := by
  refine isotopic_of_framing_family L L' hL
    (fun u i t => (1 - u) • L.framing i t + u • L'.framing i t) ?_ ?_ h ?_ ?_
  · intro i
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => L.framing i p.2 :=
      (L.contDiff_framing i).comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => L'.framing i p.2 :=
      (L'.contDiff_framing i).comp contDiff_snd
    exact ((contDiff_const.sub contDiff_fst).smul h1).add (contDiff_fst.smul h2)
  · intro u _ i t
    simp only [L.periodic_framing i t, L'.periodic_framing i t]
  · intro i t
    simp
  · intro i t
    simp

/-- Adding a tangent field to the field of a framed link stays in its framed isotopy class.  In
particular the field may be replaced by its component normal to the link. -/
theorem isotopic_add_tangent (L L' : FramedLink F n) (hL : ∀ i t, L.toFun i t = L'.toFun i t)
    (g : Fin n → ℝ → ℝ)
    (hL' : ∀ i t, L'.framing i t = L.framing i t + g i t • deriv (L.toFun i) t) :
    L.IsotopicB L' := by
  refine isotopic_of_framing_segment L L' hL ?_
  intro u _ i t c hc
  rw [hL' i t] at hc
  apply L.not_tangent i t (c - u * g i t)
  have h2 : (1 - u) • L.framing i t + u • (L.framing i t + g i t • deriv (L.toFun i) t) =
      L.framing i t + (u * g i t) • deriv (L.toFun i) t := by
    rw [smul_add, smul_smul, ← add_assoc, ← add_smul]
    simp
  rw [h2] at hc
  rw [sub_smul, ← hc]
  simp

end FramedLink

end Knot
