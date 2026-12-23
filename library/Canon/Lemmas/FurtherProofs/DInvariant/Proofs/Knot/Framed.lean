import Canon.Knot.Framed
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Analysis.PlaneFamily

/-!
# Isotopy of framed links

## Main results

* `FurtherProofs.DInvariant.Knot.FramedLink.IsotopicB.toLink`,
  `FurtherProofs.DInvariant.Knot.FramedLink.Equivalent.toLink`: forgetting the field turns a
  framed isotopy into an isotopy of links.
* `FurtherProofs.DInvariant.Knot.FramedLink.isotopic_of_family`: a jointly smooth family of curves
  and fields whose members over `[0, 1]` are framed links gives a framed isotopy. -/

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant.Knot

open _root_.Knot

open FurtherProofs.DInvariant

namespace FramedLink

open _root_.Knot.FramedLink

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

/-! ### The blackboard framing -/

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

/-- The links under a smooth family of framed links form a smooth family of links. -/
theorem IsSmoothFamily.toLink {G : ℝ → FramedLink F n} (hG : IsSmoothFamily G) :
    Link.IsSmoothFamily fun u => (G u).toLink := fun i =>
  Link.contMDiff_prod_iff_contDiff.2 (hG.1 i)

/-! ### Framed isotopy is an equivalence relation -/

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

/-- Forgetting the fields of a framed isotopy leaves an isotopy of links. -/
theorem IsotopicB.toLink {L L' : FramedLink F n} (h : L.IsotopicB L') :
    L.toLink.IsotopicB L'.toLink := by
  obtain ⟨G, hG, rfl, rfl⟩ := isotopic_iff.1 h
  exact ⟨fun u => (G u).toLink, hG.toLink, rfl, rfl⟩

/-! ### Equivalence of framed oriented links -/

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

end FramedLink

end FurtherProofs.DInvariant.Knot
