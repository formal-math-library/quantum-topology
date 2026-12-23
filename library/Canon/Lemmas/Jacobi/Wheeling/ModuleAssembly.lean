import Canon.Lemmas.Jacobi.Wheeling.Pairing
import Canon.Lemmas.Jacobi.Wheeling.DoublingSymm
import Canon.Lemmas.Jacobi.Wheeling.SiteEmb
import Canon.Lemmas.Jacobi.Wheeling.Locality
import Canon.Lemmas.Jacobi.Wheeling.Graft

/-!
# The Wheeling theorem for modules, from a contraction of two colours

Let `z` be a strand and `x`, `y` plain colours of a set of sites `S`, and let diagrams on a
second set of sites `T`, with a plain colour `a`, be read in `S` in two ways: with the legs of
colour `a` at a plain colour `t` of `S`, and with these legs on the strand `z`. A *contraction*
`Θ` of the colours `y` and `t` joins all legs of colour `y` of a diagram to all its legs of
colour `t` by edges, in all ways. This file derives the multiplicativity of `χ ∘ ∂_Ω` for the
action of open diagrams on the diagrams on `T`, up to a submodule `N` that absorbs the
contractions of link relators, from the identity of the kernels of the Wheeling theorem modulo
link relators and from the properties of `Θ`: locality, adjunction with the operators of open
diagrams, its values on struts and on link relators.

## Main statements

* `Jacobi.TangleSpace.sum_contraction_component_kernel_mul`: the contraction with the kernel
  `Ω(y) · exp Y` represents `χ ∘ ∂_Ω` at the colour `a`.
* `Jacobi.TangleSpace.symmetrizationAt_wheelingMap_union_sub_mem_of_contraction`: the
  multiplicativity of `χ ∘ ∂_Ω` for the action of open diagrams, up to `N`.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram GradedCompletion

section central

variable (k : Type*) [CommRing k] [Invertible (2 : k)] {S : Type} [DecidableEq S]
  (κ : S → SiteKind) [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]
  {x : S} (hx : κ x = SiteKind.asterisk)

/-- An open diagram placed at a plain colour has no legs on the strands. -/
theorem colourHom_mem_freeLegged (c : OpenSpace k) :
    colourHom k κ x hx c ∈ freeLegged (k := k) κ := by
  induction c using induction_on with
  | h0 => rw [map_zero]; exact Submodule.zero_mem _
  | hof C =>
    rw [colourHom_apply, stack_one_def, union_of_of]
    refine Submodule.subset_span ⟨_, fun u hu => ?_, rfl⟩
    have hux : u ≠ x := fun h => by rw [h, hx] at hu; cases hu
    change (if u = x then (C.legs ()).map (Sum.inl : C.L → C.L ⊕ Empty) else []) ++
      (([] : List Empty).map (Sum.inr : Empty → C.L ⊕ Empty)) = []
    rw [if_neg hux]
    rfl
  | hadd c d hc hd => rw [map_add]; exact Submodule.add_mem _ hc hd
  | hsmul r c hc => rw [map_smul]; exact Submodule.smul_mem _ r hc

end central

section contraction

variable (k : Type*) [Field k] [CharZero k] {S : Type} [DecidableEq S] (κ : S → SiteKind)
  [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]
  {T : Type} [DecidableEq T] (κT κT' : T → SiteKind)
  {e e' : T → S} {r r' : S → Option T} (h : Function.IsPartialInv e r)
  (h' : Function.IsPartialInv e' r') (he : ∀ s, κ (e s) = κT s) (he' : ∀ s, κ (e' s) = κT' s)
  {z y : S} {a : T} (hzy : z ≠ y) (hy : κ y = SiteKind.asterisk)
  (ha : κT a = SiteKind.asterisk) (ha' : κT' a = SiteKind.interval)
  (hκT' : ∀ s, s ≠ a → κT' s = κT s)
  (Θ : TangleSpace k κ →ₗ[k] TangleSpace k κ)

omit [DecidableEq T] in
/-- The operator of a term of the wheels element at a colour keeps the combinations of diagrams
with at most `N` legs of that colour. -/
theorem diffOp_component_wheelsElement_mem_legsLE_site {w : TangleSpace k κT} {N : ℕ}
    (hw : w ∈ legsLE k κT a N) (i : ℕ) :
    diffOp k a (Or.inl ha) (component _ i (wheelsElement k)) w ∈ legsLE k κT a (N - i) := by
  by_cases hi : i ≤ N
  · exact diffOp_apply_mem_legsLE k a _ (component_wheelsElement_mem_balancedPart k i)
      (by rwa [Nat.sub_add_cancel hi])
  · rw [diffOp_apply_eq_zero_of_mem_legsLE k a _ (component_wheelsElement_mem_balancedPart k i)
      hw (by omega)]
    exact Submodule.zero_mem _

omit [DecidableEq T] in
/-- The contraction of a term of the kernel `Ω(y) · exp Y` with a diagram on `T`: the sum, over
`i + j = d`, of the contractions of `j` struts, divided by `j!`, with the image of the diagram
under the operator of the term of degree `i` of the wheels element. -/
theorem contraction_component_kernel_mul
    (hadj : ∀ (c : OpenSpace k) (f : TangleSpace k κ),
      Θ (colourHom k κ y hy c * f) = Θ (diffOp k (e a) (Or.inl ((he a).trans ha)) c f))
    (hya : y ≠ e a) (hza : z ≠ e a) (w : TangleSpace k κT) (d : ℕ) :
    Θ (component (degreePart k κ) d (kernel k κ z y hzy hy) * embedSites k κT κ h he w)
      = ∑ q ∈ Finset.antidiagonal d, (q.2.factorial : k)⁻¹ •
          Θ (of k κ (struts z y hzy q.2) * embedSites k κT κ h he
            (diffOp k a (Or.inl ha) (component _ q.1 (wheelsElement k)) w)) := by
  rw [component_kernel, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [mul_assoc, hadj, smul_mul_assoc, map_smul, map_smul,
    diffOp_mul_of_legFree_eq_left κ (e a) (Or.inl ((he a).trans ha)) _
      (legFree_of_struts κ (e a) (Or.inl ((he a).trans ha)) hzy (Ne.symm hza) (Ne.symm hya) q.2),
    embedSites_diffOp k κT κ h he a (Or.inl ha) (Or.inl ((he a).trans ha))]

variable
  (hstr : ∀ (W : TangleDiagram T) (n : ℕ),
    Θ (of k κ (struts z y hzy n) * embedSites k κT κ h he (of k κT W))
      = if n = W.numLegs a then
          (n.factorial : k) • embedSites k κT' κ h' he'
            (symmetrizationAt k a κT κT' (Or.inl ⟨ha, ha'⟩) hκT' (of k κT W))
        else 0)

include hstr in
/-- The contraction of more than `m` struts with a combination of diagrams with at most `m`
legs of the colour `a` vanishes. -/
theorem contraction_struts_mul_eq_zero {w : TangleSpace k κT} {m n : ℕ}
    (hw : w ∈ legsLE k κT a m) (hmn : m < n) :
    Θ (of k κ (struts z y hzy n) * embedSites k κT κ h he w) = 0 := by
  have key : legsLE k κT a m ≤ LinearMap.ker
      (Θ ∘ₗ LinearMap.mulLeft k (of k κ (struts z y hzy n)) ∘ₗ embedSites k κT κ h he) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨W, hW, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, hstr, if_neg]
    omega
  exact LinearMap.mem_ker.mp (key hw)

include hstr in
/-- For a combination `w` of diagrams with at most `N` legs of the colour `a`, the contraction
of `j` struts with the image of `w` under the operator of the term of degree `i` of the wheels
element vanishes when `i + j > N`. -/
theorem contraction_struts_mul_diffOp_eq_zero {w : TangleSpace k κT} {N i j : ℕ}
    (hw : w ∈ legsLE k κT a N) (hij : N < i + j) :
    Θ (of k κ (struts z y hzy j) * embedSites k κT κ h he
      (diffOp k a (Or.inl ha) (component _ i (wheelsElement k)) w)) = 0 := by
  by_cases hi : i ≤ N
  · exact contraction_struts_mul_eq_zero k κ κT κT' h h' he he' hzy ha ha' hκT' Θ hstr
      (diffOp_component_wheelsElement_mem_legsLE_site k κT ha hw i) (by omega)
  · rw [diffOp_apply_eq_zero_of_mem_legsLE k a _ (component_wheelsElement_mem_balancedPart k i)
      hw (by omega), map_zero, mul_zero, map_zero]

include hstr in
/-- The contractions of `j` struts, divided by `j!`, with a combination `w` of diagrams with at
most `N` legs of the colour `a`, summed over `j ≤ N`, give the symmetrization of `w`, read with
the legs of colour `a` on the strand. -/
theorem sum_contraction_struts_mul {w : TangleSpace k κT} {N : ℕ}
    (hw : w ∈ legsLE k κT a N) :
    ∑ j ∈ Finset.range (N + 1), (j.factorial : k)⁻¹ •
        Θ (of k κ (struts z y hzy j) * embedSites k κT κ h he w)
      = embedSites k κT' κ h' he'
          (symmetrizationAt k a κT κT' (Or.inl ⟨ha, ha'⟩) hκT' w) := by
  have key : legsLE k κT a N ≤ LinearMap.eqLocus
      (∑ j ∈ Finset.range (N + 1), (j.factorial : k)⁻¹ •
        (Θ ∘ₗ LinearMap.mulLeft k (of k κ (struts z y hzy j)) ∘ₗ embedSites k κT κ h he))
      (embedSites k κT' κ h' he' ∘ₗ
        symmetrizationAt k a κT κT' (Or.inl ⟨ha, ha'⟩) hκT') := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨W, hW, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_eqLocus, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [Finset.sum_eq_single (W.numLegs a)]
    · rw [hstr, if_pos rfl, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_smul]
    · intro j _ hj
      rw [hstr, if_neg hj, smul_zero]
    · intro hn
      exact absurd (Finset.mem_range.mpr (by omega)) hn
  have hsum := LinearMap.mem_eqLocus.mp (key hw)
  rw [LinearMap.sum_apply] at hsum
  simpa only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply] using hsum

variable
  (hadj : ∀ (c : OpenSpace k) (f : TangleSpace k κ),
    Θ (colourHom k κ y hy c * f) = Θ (diffOp k (e a) (Or.inl ((he a).trans ha)) c f))

include hstr hadj in
/-- The contraction of a term of degree above `N` of the kernel `Ω(y) · exp Y` with a
combination of diagrams with at most `N` legs of the colour `a` vanishes. -/
theorem contraction_component_kernel_mul_eq_zero (hya : y ≠ e a) (hza : z ≠ e a)
    {w : TangleSpace k κT} {N d : ℕ} (hw : w ∈ legsLE k κT a N) (hd : N < d) :
    Θ (component (degreePart k κ) d (kernel k κ z y hzy hy) * embedSites k κT κ h he w) = 0 := by
  rw [contraction_component_kernel_mul k κ κT h he hzy hy ha Θ hadj hya hza]
  refine Finset.sum_eq_zero fun q hq => ?_
  have hq' := Finset.mem_antidiagonal.mp hq
  rw [contraction_struts_mul_diffOp_eq_zero k κ κT κT' h h' he he' hzy ha ha' hκT' Θ hstr hw
    (by omega), smul_zero]

include hstr hadj in
/-- **The contraction with the kernel represents `χ ∘ ∂_Ω`.** The contractions of the terms of
degree at most `N` of the kernel `Ω(y) · exp Y` with a combination `w` of diagrams with at most
`N` legs of the colour `a` add up to the symmetrization of `∂_Ω w`, read with the legs of colour
`a` on the strand. -/
theorem sum_contraction_component_kernel_mul (hya : y ≠ e a) (hza : z ≠ e a)
    {w : TangleSpace k κT} {N : ℕ} (hw : w ∈ legsLE k κT a N) :
    ∑ d ∈ Finset.range (N + 1),
        Θ (component (degreePart k κ) d (kernel k κ z y hzy hy) * embedSites k κT κ h he w)
      = embedSites k κT' κ h' he'
          (symmetrizationAt k a κT κT' (Or.inl ⟨ha, ha'⟩) hκT'
            (wheelingMap k a (Or.inl ha) w)) := by
  rw [Finset.sum_congr rfl fun d _ =>
      contraction_component_kernel_mul k κ κT h he hzy hy ha Θ hadj hya hza w d,
    Finset.sum_range_sum_antidiagonal_eq_sum_range_sum_range
      (fun i j => (j.factorial : k)⁻¹ •
        Θ (of k κ (struts z y hzy j) * embedSites k κT κ h he
          (diffOp k a (Or.inl ha) (component _ i (wheelsElement k)) w))) N
      (fun i j _ hij => by
        rw [contraction_struts_mul_diffOp_eq_zero k κ κT κT' h h' he he' hzy ha ha' hκT' Θ hstr
          hw hij, smul_zero]),
    Finset.sum_congr rfl fun i _ =>
      sum_contraction_struts_mul k κ κT κT' h h' he he' hzy ha ha' hκT' Θ hstr
        (legsLE_mono k κT a (Nat.sub_le N i)
          (diffOp_component_wheelsElement_mem_legsLE_site k κT ha hw i)),
    ← map_sum, ← map_sum, wheelingMap_eq_diffOpUpTo k a _ hw, diffOpUpTo_apply,
    LinearMap.sum_apply]

variable {x p : S} (hzx : z ≠ x) (hx : κ x = SiteKind.asterisk) (hxy : x ≠ y)

omit [DecidableEq T] in
/-- The pairing of an open diagram `b` with a term of the kernel `Ω(x) · exp X` has no legs at
a plain colour other than `x`. -/
theorem legFree_legFree_diffOp_component_kernel {s : S} (hs : κ s = SiteKind.asterisk)
    (hxs : x ≠ s) (hzs : z ≠ s) (b : OpenSpace k) (d : ℕ) :
    legFree κ s (Or.inl hs) (legFree κ x (Or.inl hx) (diffOp k x (Or.inl hx) b
        (component (degreePart k κ) d (kernel k κ z x hzx hx))))
      = legFree κ x (Or.inl hx) (diffOp k x (Or.inl hx) b
        (component (degreePart k κ) d (kernel k κ z x hzx hx))) := by
  rw [legFree_comm, legFree_diffOp_of_ne κ hxs,
    legFree_component_kernel k κ hx hs hzx (Ne.symm hzs) (Ne.symm hxs)]

include hxy in
omit [DecidableEq T] in
/-- The pairing of an open diagram `b`, at the colour `x`, with a term of the difference of the
product of the kernels at `x` and `y` and the doubling of the kernel at `x`: the sum of the
pairings of `b` with the terms of the kernel at `x`, times the terms of the kernel at `y`, minus
the image of a term of the kernel at `y` under the operator of `b` at `y`. -/
theorem legFree_diffOp_component_kernel_mul_kernel_sub (b : OpenSpace k) (d : ℕ) :
    legFree κ x (Or.inl hx) (diffOp k x (Or.inl hx) b
        (component (degreePart k κ) d (kernel k κ z x hzx hx * kernel k κ z y hzy hy)
          - component (degreePart k κ) d
              (doublingSeries k κ x y hx hy (kernel k κ z x hzx hx))))
      = ∑ q ∈ Finset.antidiagonal d,
          legFree κ x (Or.inl hx) (diffOp k x (Or.inl hx) b
            (component (degreePart k κ) q.1 (kernel k κ z x hzx hx))) *
          component (degreePart k κ) q.2 (kernel k κ z y hzy hy)
        - diffOp k y (Or.inl hy) b (component (degreePart k κ) d (kernel k κ z y hzy hy)) := by
  rw [map_sub, map_sub, legFree_diffOp_doublingSeries_kernel k κ hx hy hzx hzy hxy b d,
    component_mul, map_sum, map_sum]
  refine congrArg (· - _) (Finset.sum_congr rfl fun q _ => ?_)
  have hG := legFree_component_kernel k κ hy hx hzy (Ne.symm hzx) hxy q.2
  rw [diffOp_mul_of_legFree_eq κ x (Or.inl hx) b _ hG, legFree_mul, hG]

omit [DecidableEq T] in
/-- The pairing of an open diagram with the difference of the product of the kernels and the
doubled kernel, in the form of the previous statement, has no legs at a plain colour other than
`x` and `y`. -/
theorem legFree_sum_legFree_diffOp_mul_sub {s : S} (hs : κ s = SiteKind.asterisk)
    (hxs : x ≠ s) (hys : y ≠ s) (hzs : z ≠ s) (b : OpenSpace k) (d : ℕ) :
    legFree κ s (Or.inl hs)
        (∑ q ∈ Finset.antidiagonal d,
          legFree κ x (Or.inl hx) (diffOp k x (Or.inl hx) b
            (component (degreePart k κ) q.1 (kernel k κ z x hzx hx))) *
          component (degreePart k κ) q.2 (kernel k κ z y hzy hy)
        - diffOp k y (Or.inl hy) b (component (degreePart k κ) d (kernel k κ z y hzy hy)))
      = ∑ q ∈ Finset.antidiagonal d,
          legFree κ x (Or.inl hx) (diffOp k x (Or.inl hx) b
            (component (degreePart k κ) q.1 (kernel k κ z x hzx hx))) *
          component (degreePart k κ) q.2 (kernel k κ z y hzy hy)
        - diffOp k y (Or.inl hy) b (component (degreePart k κ) d (kernel k κ z y hzy hy)) := by
  rw [map_sub, map_sum, legFree_diffOp_of_ne κ hys,
    legFree_component_kernel k κ hy hs hzy (Ne.symm hzs) (Ne.symm hys)]
  refine congrArg (· - _) (Finset.sum_congr rfl fun q _ => ?_)
  rw [legFree_mul, legFree_legFree_diffOp_component_kernel k κ hzx hx hs hxs hzs,
    legFree_component_kernel k κ hy hs hzy (Ne.symm hzs) (Ne.symm hys)]

variable
  (hadj' : ∀ (c : OpenSpace k) (f : TangleSpace k κ),
    Θ (colourHom k κ (e a) ((he a).trans ha) c * f) = Θ (diffOp k y (Or.inl hy) c f))

include hadj' in
/-- The contraction of the image of a term of the kernel `Ω(y) · exp Y` under the operator of an
open diagram `b` at `y` with a diagram `w` on `T`: the contraction of the term with the disjoint
union of `b` and `w`. -/
theorem contraction_diffOp_component_kernel_mul (hry : r y = none) (b : OpenSpace k)
    (w : TangleSpace k κT) (d : ℕ) :
    Θ (diffOp k y (Or.inl hy) b (component (degreePart k κ) d (kernel k κ z y hzy hy)) *
        embedSites k κT κ h he w)
      = Θ (component (degreePart k κ) d (kernel k κ z y hzy hy) *
          embedSites k κT κ h he (union k κT a (Or.inl ha) b w)) := by
  rw [← diffOp_mul_of_legFree_eq κ y (Or.inl hy) b _
      (legFree_embedSites_of_eq_none k κT κ h he (Or.inl hy) hry w),
    ← hadj', ← mul_assoc,
    mul_comm_of_mem_freeLegged (colourHom_mem_freeLegged k κ ((he a).trans ha) b), mul_assoc,
    ← union_eq_colourHom_mul,
    ← embedSites_union k κT κ h he a (Or.inl ha) (Or.inl ((he a).trans ha))]

include hstr hadj hadj' hxy in
/-- **The Wheeling theorem for modules, from a contraction.** Let `z` be a strand and `x`, `y`,
`p` plain colours of `S`, let the diagrams on `T` be read in `S` with their legs of the plain
colour `a` at a plain colour `t = e a` and, in a second way, on the strand `z`, and let `Θ` be a
linear map with the properties of the contraction of the colours `y` and `t`: it is linear over
the diagrams without legs at `y` and `t`, the product with an open diagram at one of the two
colours is adjoint to the operator of that diagram at the other, the contraction of `n` struts
from `z` to `y` with a diagram `W` on `T` is `n!` times the symmetrization of `W` when `W` has
`n` legs of colour `a` and zero otherwise, and the contractions of the link relators at `y`
without legs at `t` and `p`, times diagrams on `T`, lie in a submodule `N`. If the product of
the kernels `Ω(x) · exp X` and `Ω(y) · exp Y` and the doubling of the first agree, term by term,
up to link relators at `x` and `y`, then, up to `N`, the map `χ ∘ ∂_Ω` at the colour `a` carries
the disjoint union of an open diagram `b` and `w` to the product of `χ (∂_Ω b)`, placed on the
strand, and `χ (∂_Ω w)`. -/
theorem symmetrizationAt_wheelingMap_union_sub_mem_of_contraction
    (hz : κ z = SiteKind.interval) (hp : κ p = SiteKind.asterisk)
    (hxa : x ≠ e a) (hya : y ≠ e a) (hza : z ≠ e a) (hxp : x ≠ p) (hyp : y ≠ p) (hzp : z ≠ p)
    (hry : r y = none) (N : Submodule k (TangleSpace k κ))
    (hI : ∀ d, component (degreePart k κ) d (kernel k κ z x hzx hx * kernel k κ z y hzy hy)
        - component (degreePart k κ) d (doublingSeries k κ x y hx hy (kernel k κ z x hzx hx))
      ∈ linkRelators κ x ⊔ linkRelators κ y)
    (hloc : ∀ g f : TangleSpace k κ, legFree κ y (Or.inl hy) g = g →
      legFree κ (e a) (Or.inl ((he a).trans ha)) g = g → Θ (g * f) = g * Θ f)
    (hrel : ∀ (c : OpenSpace k) (R : TangleSpace k κ), R ∈ linkRelators κ y →
      legFree κ x (Or.inl hx) (diffOp k x (Or.inl hx) c R) ∈ linkRelators κ y)
    (hK : ∀ (R : TangleSpace k κ) (w : TangleSpace k κT), R ∈ linkRelators κ y →
      Θ (legFree κ (e a) (Or.inl ((he a).trans ha)) (legFree κ p (Or.inl hp) R) *
        embedSites k κT κ h he w) ∈ N)
    (b : OpenSpace k) (w : TangleSpace k κT) :
    embedSites k κT' κ h' he'
          (symmetrizationAt k a κT κT' (Or.inl ⟨ha, ha'⟩) hκT'
            (wheelingMap k a (Or.inl ha) (union k κT a (Or.inl ha) b w)))
        - placeAt k κ z hz
            (symmetrizationAt k () (fun _ : Unit => SiteKind.asterisk)
              (fun _ : Unit => SiteKind.interval) (Or.inl ⟨rfl, rfl⟩)
              (fun t ht => absurd (Subsingleton.elim t ()) ht)
              (wheelingMap k () (Or.inl rfl) b)) *
          embedSites k κT' κ h' he'
            (symmetrizationAt k a κT κT' (Or.inl ⟨ha, ha'⟩) hκT'
              (wheelingMap k a (Or.inl ha) w))
      ∈ N := by
  obtain ⟨P, hP⟩ := exists_mem_legsLE k (fun _ : Unit => SiteKind.asterisk) () b
  obtain ⟨Q, hQ⟩ := exists_mem_legsLE k κT a w
  obtain ⟨R, hR⟩ := exists_mem_legsLE k κT a (union k κT a (Or.inl ha) b w)
  have hbD : b ∈ legsLE k (fun _ : Unit => SiteKind.asterisk) () (P + Q + R) :=
    legsLE_mono k _ () (by omega) hP
  have hwD : w ∈ legsLE k κT a (P + Q + R) := legsLE_mono k κT a (by omega) hQ
  have huD : union k κT a (Or.inl ha) b w ∈ legsLE k κT a (P + Q + R) :=
    legsLE_mono k κT a (by omega) hR
  -- the pairing of `b` with the difference of the kernels is a link relator at `y` without
  -- legs at `t` and `p`
  have hmem : ∀ d, Θ ((∑ q ∈ Finset.antidiagonal d,
        legFree κ x (Or.inl hx) (diffOp k x (Or.inl hx) b
          (component (degreePart k κ) q.1 (kernel k κ z x hzx hx))) *
        component (degreePart k κ) q.2 (kernel k κ z y hzy hy)
      - diffOp k y (Or.inl hy) b (component (degreePart k κ) d (kernel k κ z y hzy hy))) *
        embedSites k κT κ h he w) ∈ N := by
    intro d
    have hE := legFree_diffOp_component_kernel_mul_kernel_sub k κ hzy hy hzx hx hxy b d
    obtain ⟨R₁, h₁, R₂, h₂, hsum⟩ := Submodule.mem_sup.mp (hI d)
    have hEy := hrel b R₂ h₂
    have hE' : legFree κ x (Or.inl hx) (diffOp k x (Or.inl hx) b R₂)
        = legFree κ x (Or.inl hx) (diffOp k x (Or.inl hx) b
          (component (degreePart k κ) d (kernel k κ z x hzx hx * kernel k κ z y hzy hy)
            - component (degreePart k κ) d
                (doublingSeries k κ x y hx hy (kernel k κ z x hzx hx)))) := by
      rw [← hsum, map_add, map_add, legFree_diffOp_eq_zero_of_mem_linkRelators κ x hx b h₁,
        zero_add]
    rw [hE', hE] at hEy
    have hK' := hK _ w hEy
    rwa [legFree_sum_legFree_diffOp_mul_sub k κ hzy hy hzx hx hp hxp hyp hzp b d,
      legFree_sum_legFree_diffOp_mul_sub k κ hzy hy hzx hx ((he a).trans ha) hxa hya hza b d]
      at hK'
  have hsum := Submodule.sum_mem N fun d (_ : d ∈ Finset.range (P + Q + R + 1)) => hmem d
  -- the value of the sum
  have hval : ∀ d, Θ ((∑ q ∈ Finset.antidiagonal d,
        legFree κ x (Or.inl hx) (diffOp k x (Or.inl hx) b
          (component (degreePart k κ) q.1 (kernel k κ z x hzx hx))) *
        component (degreePart k κ) q.2 (kernel k κ z y hzy hy)
      - diffOp k y (Or.inl hy) b (component (degreePart k κ) d (kernel k κ z y hzy hy))) *
        embedSites k κT κ h he w)
      = ∑ q ∈ Finset.antidiagonal d,
          legFree κ x (Or.inl hx) (diffOp k x (Or.inl hx) b
            (component (degreePart k κ) q.1 (kernel k κ z x hzx hx))) *
          Θ (component (degreePart k κ) q.2 (kernel k κ z y hzy hy) * embedSites k κT κ h he w)
        - Θ (component (degreePart k κ) d (kernel k κ z y hzy hy) *
            embedSites k κT κ h he (union k κT a (Or.inl ha) b w)) := by
    intro d
    rw [sub_mul, map_sub, Finset.sum_mul, map_sum,
      contraction_diffOp_component_kernel_mul k κ κT h he hzy hy ha Θ hadj' hry b w d]
    refine congrArg (· - _) (Finset.sum_congr rfl fun q _ => ?_)
    rw [mul_assoc, hloc _ _ (legFree_legFree_diffOp_component_kernel k κ hzx hx hy hxy hzy b q.1)
      (legFree_legFree_diffOp_component_kernel k κ hzx hx ((he a).trans ha) hxa hza b q.1)]
  rw [Finset.sum_congr rfl fun d _ => hval d, Finset.sum_sub_distrib,
    Finset.sum_range_sum_antidiagonal_eq_sum_range_sum_range
      (fun i j => legFree κ x (Or.inl hx) (diffOp k x (Or.inl hx) b
            (component (degreePart k κ) i (kernel k κ z x hzx hx))) *
          Θ (component (degreePart k κ) j (kernel k κ z y hzy hy) * embedSites k κT κ h he w))
      (P + Q + R)
      (fun i j _ hij => by
        by_cases hi : P < i
        · rw [legFree_diffOp_component_kernel_eq_zero k κ hzx hx hP hi, zero_mul]
        · rw [contraction_component_kernel_mul_eq_zero k κ κT κT' h h' he he' hzy hy ha ha' hκT'
            Θ hstr hadj hya hza hQ (by omega), mul_zero]),
    ← Finset.sum_mul_sum, sum_legFree_diffOp_component_kernel k κ hzx hz hx hbD,
    sum_contraction_component_kernel_mul k κ κT κT' h h' he he' hzy hy ha ha' hκT' Θ hstr hadj
      hya hza hwD,
    sum_contraction_component_kernel_mul k κ κT κT' h h' he he' hzy hy ha ha' hκT' Θ hstr hadj
      hya hza huD] at hsum
  have hneg := Submodule.neg_mem N hsum
  rwa [neg_sub] at hneg

end contraction

end TangleSpace

end Jacobi

end
