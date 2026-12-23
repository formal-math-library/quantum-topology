import Canon.Lemmas.Jacobi.Wheeling.StrutGlue
import Canon.Lemmas.Jacobi.Wheeling.Adjunction
import Canon.Lemmas.Jacobi.Wheeling.DoublingPairing
import Canon.Lemmas.Jacobi.Wheeling.FuseSum
import Canon.Lemmas.Jacobi.Wheeling.DiffOpComm
import Canon.Lemmas.Jacobi.WheelingExp
import Canon.Jacobi.SymmetrizationAt

/-!
# The pairing with the kernel of the Wheeling theorem

Let `z` be a strand of the skeleton and `x` a plain colour. An open diagram `c` is paired with a
diagram `f` on these sites by gluing all legs of `c` to legs of `f` at `x` and keeping the
diagrams without legs at `x`: the pairing is `legFree (∂_c f)`. The pairing of `c` with `n`
struts from `z` to `x` is `n!` times the symmetrization of the part of `c` with `n` legs, placed
on the strand `z`. Hence the pairing of `c` with the kernel `Ω(x) · exp X`, summed over the
terms of the kernel, is the symmetrization of `∂_Ω c`, placed on `z`: the kernel represents the
map `χ ∘ ∂_Ω` of the Wheeling theorem.

Pairing two open diagrams `a` and `b`, at two colours `x` and `y`, with the product of the two
kernels gives the product of `χ (∂_Ω a)` and `χ (∂_Ω b)`, and with the doubling of one kernel
gives `χ (∂_Ω (a b))`; the pairing kills the link relators at `x` and `y`. So the Wheeling
theorem on a strand follows once the product of the kernels and the doubled kernel agree up to
link relators, term by term.

## Main statements

* `Jacobi.TangleSpace.legFree_diffOp_of_struts`: the pairing of an open diagram with struts.
* `Jacobi.TangleSpace.sum_legFree_diffOp_component_kernel`: the pairing with the kernel.
* `Jacobi.TangleSpace.legFree_legFree_diffOp_diffOp_eq_zero`: the pairing at two colours kills
  the link relators at these colours.
* `Jacobi.TangleSpace.symmetrizationAt_wheelingMap_union_of_kernel`: the multiplicativity of
  `χ ∘ ∂_Ω` on a strand, from the identity of the kernels modulo link relators.
-/

noncomputable section

namespace Jacobi

open TangleDiagram GradedCompletion

/-- The term of degree `d` of the wheels element is a combination of diagrams with `d` legs and
`d` trivalent vertices. -/
theorem component_wheelsElement_mem_balancedPart (k : Type*) [Field k] [CharZero k] (d : ℕ) :
    component _ d (wheelsElement k) ∈ OpenSpace.balancedPart k d := by
  obtain ⟨P, hΩ, -, hPb, -⟩ := exists_wheelsElement_eq_exp k
  rw [hΩ]
  exact GradedCompletion.component_exp_mem P hPb d

namespace TangleSpace

variable (k : Type*) [Field k] [CharZero k] {S : Type} [DecidableEq S] (κ : S → SiteKind)
  [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]
  {z x : S} (hzx : z ≠ x) (hz : κ z = SiteKind.interval) (hx : κ x = SiteKind.asterisk)

/-- The pairing of an open diagram `C` with `n` struts from the strand `z` to the colour `x`:
`n!` times the symmetrization of `C`, placed on `z`, when `C` has `n` legs, and zero
otherwise. -/
theorem legFree_diffOp_of_struts (C : TangleDiagram Unit) (n : ℕ) :
    legFree κ x (Or.inl hx) (diffOp k x (Or.inl hx) (of k _ C) (of k κ (struts z x hzx n))) =
      if n = C.numLegs () then
        (n.factorial : k) • placeAt k κ z hz
          (symmetrizationAt k () (fun _ : Unit => SiteKind.asterisk)
            (fun _ : Unit => SiteKind.interval) (Or.inl ⟨rfl, rfl⟩)
            (fun t ht => absurd (Subsingleton.elim t ()) ht) (of k _ C))
      else 0 := by
  rw [diffOp_of_of, TangleDiagram.legFree_diffOp_struts, ← C.numLegs_unit]
  split_ifs with h
  · subst h
    have hχ : symmetrizationAt k () (fun _ : Unit => SiteKind.asterisk)
        (fun _ : Unit => SiteKind.interval) (Or.inl ⟨rfl, rfl⟩)
        (fun t ht => absurd (Subsingleton.elim t ()) ht) (of k _ C)
      = ((C.numLegs ()).factorial : k)⁻¹ •
        ((C.legs ()).permutations.map fun l => of k _ (C.setLegs () l)).sum :=
      lift_of _ _ _ _ _ _ C
    rw [hχ, map_smul, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_smul, map_list_sum,
      List.map_map]
    refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
    exact (placeAt_of k κ z hz _).symm
  · rfl

/-- The pairing of a combination of open diagrams with at most `m` legs with more than `m`
struts vanishes. -/
theorem legFree_diffOp_struts_eq_zero_of_mem_legsLE {c : OpenSpace k} {m n : ℕ}
    (hc : c ∈ legsLE k (fun _ : Unit => SiteKind.asterisk) () m) (hmn : m < n) :
    legFree κ x (Or.inl hx) (diffOp k x (Or.inl hx) c (of k κ (struts z x hzx n))) = 0 := by
  have key : legsLE k (fun _ : Unit => SiteKind.asterisk) () m ≤
      LinearMap.ker (legFree κ x (Or.inl hx) ∘ₗ
        (diffOp k x (Or.inl hx)).flip (of k κ (struts z x hzx n))) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨C, hC, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.flip_apply,
      diffOp_of_of, TangleDiagram.legFree_diffOp_struts, if_neg]
    rw [← C.numLegs_unit]
    omega
  exact LinearMap.mem_ker.mp (key hc)

/-- The pairings of a combination `c` of open diagrams with at most `N` legs with `j` struts,
divided by `j!` and summed over `j ≤ N`, give the symmetrization of `c`, placed on the
strand. -/
theorem sum_legFree_diffOp_struts {c : OpenSpace k} {N : ℕ}
    (hc : c ∈ legsLE k (fun _ : Unit => SiteKind.asterisk) () N) :
    ∑ j ∈ Finset.range (N + 1), (j.factorial : k)⁻¹ •
        legFree κ x (Or.inl hx) (diffOp k x (Or.inl hx) c (of k κ (struts z x hzx j)))
      = placeAt k κ z hz
          (symmetrizationAt k () (fun _ : Unit => SiteKind.asterisk)
            (fun _ : Unit => SiteKind.interval) (Or.inl ⟨rfl, rfl⟩)
            (fun t ht => absurd (Subsingleton.elim t ()) ht) c) := by
  have key : legsLE k (fun _ : Unit => SiteKind.asterisk) () N ≤
      LinearMap.eqLocus
        (∑ j ∈ Finset.range (N + 1), (j.factorial : k)⁻¹ •
          (legFree κ x (Or.inl hx) ∘ₗ
            (diffOp k x (Or.inl hx)).flip (of k κ (struts z x hzx j))))
        (placeAt k κ z hz ∘ₗ
          symmetrizationAt k () (fun _ : Unit => SiteKind.asterisk)
            (fun _ : Unit => SiteKind.interval) (Or.inl ⟨rfl, rfl⟩)
            (fun t ht => absurd (Subsingleton.elim t ()) ht)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨C, hC, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_eqLocus, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.flip_apply]
    rw [Finset.sum_eq_single (C.numLegs ())]
    · rw [legFree_diffOp_of_struts k κ hzx hz hx, if_pos rfl, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_smul]
    · intro j _ hj
      rw [legFree_diffOp_of_struts k κ hzx hz hx, if_neg hj, smul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  have h := LinearMap.mem_eqLocus.mp (key hc)
  rw [LinearMap.sum_apply] at h
  simpa only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.flip_apply] using h

/-- The pairing of an open diagram `c` with a term of the kernel `Ω(x) · exp X`: the sum, over
`i + j = d`, of the pairings of `∂_{Ω_i} c` with `j` struts, divided by `j!`. -/
theorem legFree_diffOp_component_kernel (c : OpenSpace k) (d : ℕ) :
    legFree κ x (Or.inl hx) (diffOp k x (Or.inl hx) c
        (component (degreePart k κ) d (kernel k κ z x hzx hx)))
      = ∑ p ∈ Finset.antidiagonal d, (p.2.factorial : k)⁻¹ •
          legFree κ x (Or.inl hx) (diffOp k x (Or.inl hx)
            (diffOp k () (Or.inl rfl) (component _ p.1 (wheelsElement k)) c)
            (of k κ (struts z x hzx p.2))) := by
  rw [component_kernel, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_smul_comm, map_smul, map_smul, ← union_eq_colourHom_mul, legFree_diffOp_union]

/-- The operator of a term of the wheels element keeps the combinations of diagrams with at
most `N` legs. -/
theorem diffOp_component_wheelsElement_mem_legsLE {c : OpenSpace k} {N : ℕ}
    (hc : c ∈ legsLE k (fun _ : Unit => SiteKind.asterisk) () N) (a : ℕ) :
    diffOp k () (Or.inl rfl) (component _ a (wheelsElement k)) c
      ∈ legsLE k (fun _ : Unit => SiteKind.asterisk) () (N - a) := by
  by_cases ha : a ≤ N
  · exact diffOp_apply_mem_legsLE k () _ (component_wheelsElement_mem_balancedPart k a)
      (by rwa [Nat.sub_add_cancel ha])
  · rw [diffOp_apply_eq_zero_of_mem_legsLE k () _ (component_wheelsElement_mem_balancedPart k a)
      hc (by omega)]
    exact Submodule.zero_mem _

/-- For a combination `c` of open diagrams with at most `N` legs, the pairing of `∂_{Ω_a} c`
with `b` struts vanishes when `a + b > N`. -/
theorem legFree_diffOp_diffOp_struts_eq_zero {c : OpenSpace k} {N a b : ℕ}
    (hc : c ∈ legsLE k (fun _ : Unit => SiteKind.asterisk) () N) (hab : N < a + b) :
    legFree κ x (Or.inl hx) (diffOp k x (Or.inl hx)
      (diffOp k () (Or.inl rfl) (component _ a (wheelsElement k)) c)
      (of k κ (struts z x hzx b))) = 0 := by
  by_cases ha : a ≤ N
  · exact legFree_diffOp_struts_eq_zero_of_mem_legsLE k κ hzx hx
      (diffOp_component_wheelsElement_mem_legsLE k hc a) (by omega)
  · rw [diffOp_apply_eq_zero_of_mem_legsLE k () _ (component_wheelsElement_mem_balancedPart k a)
      hc (by omega), map_zero, LinearMap.zero_apply, map_zero]

/-- The pairing of a combination of open diagrams with at most `N` legs with the terms of
degree above `N` of the kernel vanishes. -/
theorem legFree_diffOp_component_kernel_eq_zero {c : OpenSpace k} {N d : ℕ}
    (hc : c ∈ legsLE k (fun _ : Unit => SiteKind.asterisk) () N) (hd : N < d) :
    legFree κ x (Or.inl hx) (diffOp k x (Or.inl hx) c
      (component (degreePart k κ) d (kernel k κ z x hzx hx))) = 0 := by
  rw [legFree_diffOp_component_kernel k κ hzx hx]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [legFree_diffOp_diffOp_struts_eq_zero k κ hzx hx hc
    (by rw [Finset.mem_antidiagonal.mp hp]; exact hd), smul_zero]

/-- **The kernel represents `χ ∘ ∂_Ω`.** The pairings of a combination `c` of open diagrams
with at most `N` legs with the terms of degree at most `N` of the kernel `Ω(x) · exp X` add up
to the symmetrization of `∂_Ω c`, placed on the strand `z`. -/
theorem sum_legFree_diffOp_component_kernel {c : OpenSpace k} {N : ℕ}
    (hc : c ∈ legsLE k (fun _ : Unit => SiteKind.asterisk) () N) :
    ∑ d ∈ Finset.range (N + 1), legFree κ x (Or.inl hx) (diffOp k x (Or.inl hx) c
        (component (degreePart k κ) d (kernel k κ z x hzx hx)))
      = placeAt k κ z hz
          (symmetrizationAt k () (fun _ : Unit => SiteKind.asterisk)
            (fun _ : Unit => SiteKind.interval) (Or.inl ⟨rfl, rfl⟩)
            (fun t ht => absurd (Subsingleton.elim t ()) ht)
            (wheelingMap k () (Or.inl rfl) c)) := by
  rw [Finset.sum_congr rfl fun d _ => legFree_diffOp_component_kernel k κ hzx hx c d,
    Finset.sum_range_sum_antidiagonal_eq_sum_range_sum_range
      (fun a b => (b.factorial : k)⁻¹ •
        legFree κ x (Or.inl hx) (diffOp k x (Or.inl hx)
          (diffOp k () (Or.inl rfl) (component _ a (wheelsElement k)) c)
          (of k κ (struts z x hzx b)))) N
      (fun a b _ hab => by
        rw [legFree_diffOp_diffOp_struts_eq_zero k κ hzx hx hc hab, smul_zero]),
    Finset.sum_congr rfl fun a _ => sum_legFree_diffOp_struts k κ hzx hz hx
      (legsLE_mono k _ () (Nat.sub_le N a) (diffOp_component_wheelsElement_mem_legsLE k hc a)),
    ← map_sum, ← map_sum, wheelingMap_eq_diffOpUpTo k () _ hc, diffOpUpTo_apply,
    LinearMap.sum_apply]

section twoColours

variable {y : S} (hzy : z ≠ y) (hy : κ y = SiteKind.asterisk)

/-- The pairing with two open diagrams, one at each of two plain colours, kills the link
relators at these colours. -/
theorem legFree_legFree_diffOp_diffOp_eq_zero (hxy : x ≠ y) (a b : OpenSpace k)
    {u : TangleSpace k κ} (hu : u ∈ linkRelators κ x ⊔ linkRelators κ y) :
    legFree κ x (Or.inl hx) (legFree κ y (Or.inl hy)
      (diffOp k x (Or.inl hx) a (diffOp k y (Or.inl hy) b u))) = 0 := by
  obtain ⟨u₁, h₁, u₂, h₂, rfl⟩ := Submodule.mem_sup.mp hu
  have e1 : legFree κ x (Or.inl hx) (legFree κ y (Or.inl hy)
      (diffOp k x (Or.inl hx) a (diffOp k y (Or.inl hy) b u₁))) = 0 := by
    rw [diffOp_comm, legFree_comm, legFree_diffOp_of_ne κ (Ne.symm hxy),
      legFree_diffOp_eq_zero_of_mem_linkRelators κ x hx a h₁, map_zero, map_zero]
  have e2 : legFree κ x (Or.inl hx) (legFree κ y (Or.inl hy)
      (diffOp k x (Or.inl hx) a (diffOp k y (Or.inl hy) b u₂))) = 0 := by
    rw [legFree_diffOp_of_ne κ hxy,
      legFree_diffOp_eq_zero_of_mem_linkRelators κ y hy b h₂, map_zero, map_zero]
  rw [map_add, map_add, map_add, map_add, e1, e2, add_zero]

/-- The pairing with two open diagrams `a` and `b`, at the colours `x` and `y`, of a product of
a term of the kernel at `x` and a term of the kernel at `y` is the product of the pairing of `a`
with the first and the pairing of `b` with the second. -/
theorem legFree_legFree_diffOp_diffOp_mul_kernel (hxy : x ≠ y) (a b : OpenSpace k)
    (d₁ d₂ : ℕ) :
    legFree κ x (Or.inl hx) (legFree κ y (Or.inl hy)
        (diffOp k x (Or.inl hx) a (diffOp k y (Or.inl hy) b
          (component (degreePart k κ) d₁ (kernel k κ z x hzx hx) *
            component (degreePart k κ) d₂ (kernel k κ z y hzy hy)))))
      = legFree κ x (Or.inl hx) (diffOp k x (Or.inl hx) a
            (component (degreePart k κ) d₁ (kernel k κ z x hzx hx))) *
          legFree κ y (Or.inl hy) (diffOp k y (Or.inl hy) b
            (component (degreePart k κ) d₂ (kernel k κ z y hzy hy))) := by
  have hF := legFree_component_kernel k κ hx hy hzx (Ne.symm hzy) (Ne.symm hxy) d₁
  have hG := legFree_component_kernel k κ hy hx hzy (Ne.symm hzx) hxy d₂
  have hG' : legFree κ x (Or.inl hx) (diffOp k y (Or.inl hy) b
        (component (degreePart k κ) d₂ (kernel k κ z y hzy hy)))
      = diffOp k y (Or.inl hy) b (component (degreePart k κ) d₂ (kernel k κ z y hzy hy)) := by
    rw [legFree_diffOp_of_ne κ (Ne.symm hxy), hG]
  have s1 := diffOp_legFree_mul κ y (Or.inl hy) b
    (component (degreePart k κ) d₁ (kernel k κ z x hzx hx))
    (component (degreePart k κ) d₂ (kernel k κ z y hzy hy))
  rw [hF] at s1
  have s2 := diffOp_mul_legFree κ x (Or.inl hx) a
    (component (degreePart k κ) d₁ (kernel k κ z x hzx hx))
    (diffOp k y (Or.inl hy) b (component (degreePart k κ) d₂ (kernel k κ z y hzy hy)))
  rw [hG'] at s2
  rw [s1, s2, legFree_mul, legFree_mul, legFree_diffOp_of_ne κ hxy, hF, legFree_comm, hG']

/-- **The Wheeling theorem on a strand, from the identity of the kernels.** Let `z` be a strand
and `x`, `y` two plain colours. If the product of the kernels `Ω(x) · exp X` and `Ω(y) · exp Y`
and the doubling of the kernel `Ω(x) · exp X` agree, term by term, up to link relators at `x`
and `y`, then `χ ∘ ∂_Ω` carries the disjoint union of open diagrams to the stacking product on
a strand. -/
theorem symmetrizationAt_wheelingMap_union_of_kernel (hz : κ z = SiteKind.interval)
    (hxy : x ≠ y)
    (hI : ∀ d, component (degreePart k κ) d (kernel k κ z x hzx hx * kernel k κ z y hzy hy)
        - component (degreePart k κ) d (doublingSeries k κ x y hx hy (kernel k κ z x hzx hx))
      ∈ linkRelators κ x ⊔ linkRelators κ y)
    (a b : OpenSpace k) :
    symmetrizationAt k () (fun _ : Unit => SiteKind.asterisk)
        (fun _ : Unit => SiteKind.interval) (Or.inl ⟨rfl, rfl⟩)
        (fun t ht => absurd (Subsingleton.elim t ()) ht)
        (wheelingMap k () (Or.inl rfl) (union k _ () (Or.inl rfl) a b))
      = stack k _ (fun _ => Or.inl rfl)
          (symmetrizationAt k () (fun _ : Unit => SiteKind.asterisk)
            (fun _ : Unit => SiteKind.interval) (Or.inl ⟨rfl, rfl⟩)
            (fun t ht => absurd (Subsingleton.elim t ()) ht)
            (wheelingMap k () (Or.inl rfl) a))
          (symmetrizationAt k () (fun _ : Unit => SiteKind.asterisk)
            (fun _ : Unit => SiteKind.interval) (Or.inl ⟨rfl, rfl⟩)
            (fun t ht => absurd (Subsingleton.elim t ()) ht)
            (wheelingMap k () (Or.inl rfl) b)) := by
  obtain ⟨P, hP⟩ := exists_mem_legsLE k (fun _ : Unit => SiteKind.asterisk) () a
  obtain ⟨Q, hQ⟩ := exists_mem_legsLE k (fun _ : Unit => SiteKind.asterisk) () b
  obtain ⟨R, hR⟩ := exists_mem_legsLE k (fun _ : Unit => SiteKind.asterisk) () (a * b)
  have haN : a ∈ legsLE k (fun _ : Unit => SiteKind.asterisk) () (P + Q + R) :=
    legsLE_mono k _ () (by omega) hP
  have hbN : b ∈ legsLE k (fun _ : Unit => SiteKind.asterisk) () (P + Q + R) :=
    legsLE_mono k _ () (by omega) hQ
  have habN : a * b ∈ legsLE k (fun _ : Unit => SiteKind.asterisk) () (P + Q + R) :=
    legsLE_mono k _ () (by omega) hR
  have hd : ∀ d, ∑ p ∈ Finset.antidiagonal d,
        legFree κ x (Or.inl hx) (diffOp k x (Or.inl hx) a
            (component (degreePart k κ) p.1 (kernel k κ z x hzx hx))) *
          legFree κ y (Or.inl hy) (diffOp k y (Or.inl hy) b
            (component (degreePart k κ) p.2 (kernel k κ z y hzy hy)))
      = legFree κ x (Or.inl hx) (diffOp k x (Or.inl hx) (a * b)
          (component (degreePart k κ) d (kernel k κ z x hzx hx))) := by
    intro d
    have h0 := legFree_legFree_diffOp_diffOp_eq_zero k κ hx hy hxy a b (hI d)
    rw [map_sub, map_sub, map_sub, map_sub, sub_eq_zero,
      legFree_diffOp_diffOp_doublingSeries_kernel k κ hx hy hzx hzy hxy a b d, component_mul,
      map_sum, map_sum, map_sum, map_sum] at h0
    rw [← h0]
    exact Finset.sum_congr rfl fun p _ =>
      (legFree_legFree_diffOp_diffOp_mul_kernel k κ hzx hx hzy hy hxy a b p.1 p.2).symm
  have key : ∑ d ∈ Finset.range (P + Q + R + 1), ∑ p ∈ Finset.antidiagonal d,
        legFree κ x (Or.inl hx) (diffOp k x (Or.inl hx) a
            (component (degreePart k κ) p.1 (kernel k κ z x hzx hx))) *
          legFree κ y (Or.inl hy) (diffOp k y (Or.inl hy) b
            (component (degreePart k κ) p.2 (kernel k κ z y hzy hy)))
      = ∑ d ∈ Finset.range (P + Q + R + 1),
          legFree κ x (Or.inl hx) (diffOp k x (Or.inl hx) (a * b)
            (component (degreePart k κ) d (kernel k κ z x hzx hx))) :=
    Finset.sum_congr rfl fun d _ => hd d
  rw [Finset.sum_range_sum_antidiagonal_eq_sum_range_sum_range
      (fun i j => legFree κ x (Or.inl hx) (diffOp k x (Or.inl hx) a
            (component (degreePart k κ) i (kernel k κ z x hzx hx))) *
          legFree κ y (Or.inl hy) (diffOp k y (Or.inl hy) b
            (component (degreePart k κ) j (kernel k κ z y hzy hy)))) (P + Q + R)
      (fun i j _ hij => by
        by_cases hi : P < i
        · rw [legFree_diffOp_component_kernel_eq_zero k κ hzx hx hP hi, zero_mul]
        · rw [legFree_diffOp_component_kernel_eq_zero k κ hzy hy hQ (by omega), mul_zero]),
    ← Finset.sum_mul_sum, sum_legFree_diffOp_component_kernel k κ hzx hz hx haN,
    sum_legFree_diffOp_component_kernel k κ hzy hz hy hbN,
    sum_legFree_diffOp_component_kernel k κ hzx hz hx habN, ← placeAt_mul] at key
  have h := placeAt_injective k κ z hz key
  rw [OpenSpace.mul_def] at h
  exact h.symm

end twoColours

end TangleSpace

end Jacobi
