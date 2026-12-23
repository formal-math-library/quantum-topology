/-
Composition through the functions fixed by the middle groups.
-/
import Canon.Lemmas.FurtherNotions.Hamiltonian.Outer

/-!
# Composition over reductive middle groups

When the middle groups have normalised integrals, the composite through the reduced zero locus is
the quotient of the functions on the product that the middle groups fix by those that vanish on
the zero locus.  This quotient always exists.

## Main definitions

* `FurtherNotions.Hamiltonian.middleAction`: a middle group acts diagonally on the product.

## Main results

* `FurtherNotions.Hamiltonian.bracket_mem_momentIdeal`: functions invariant modulo the moment ideal
  bracket the ideal into itself.
* `FurtherNotions.Hamiltonian.isReducedComposite_iff_fixed`: the composite through the fixed functions.
* `FurtherNotions.Hamiltonian.exists_isReducedComposite`: the composite exists.
-/

noncomputable section

open TensorProduct RightComodule HamiltonianAlgebra GarsideBaxter.MooreTachikawa

namespace FurtherNotions.Hamiltonian

/-- Maps of the factors of a product that commute give maps of the product that commute. -/
theorem map_map_comm {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    {f f' : A →ₐ[ℂ] A} {g g' : B →ₐ[ℂ] B} (hf : ∀ x, f (f' x) = f' (f x))
    (hg : ∀ x, g (g' x) = g' (g x)) (z : A ⊗[ℂ] B) :
    Algebra.TensorProduct.map f g (Algebra.TensorProduct.map f' g' z) =
      Algebra.TensorProduct.map f' g' (Algebra.TensorProduct.map f g z) :=
  DFunLike.congr_fun (Algebra.TensorProduct.ext' fun x y ↦
    congrArg₂ (· ⊗ₜ[ℂ] ·) (hf x) (hg y) : (Algebra.TensorProduct.map f g).comp
      (Algebra.TensorProduct.map f' g') = (Algebra.TensorProduct.map f' g').comp
        (Algebra.TensorProduct.map f g)) z

variable {ι κ ν : Type} {a : ι → ComplexAlgebraicGroup} {b : κ → ComplexAlgebraicGroup}
  {c : ν → ComplexAlgebraicGroup} {X : HamiltonianAlgebra (Sum.elim a b)}
  {Y : HamiltonianAlgebra (Sum.elim b c)} {Z : HamiltonianAlgebra (Sum.elim a c)}

variable (X Y) in
/-- The diagonal Hamiltonian action of a middle group on the product. -/
def middleAction (k : κ) : HamiltonianAction (X.poisson.tensorProduct Y.poisson) (b k) :=
  HamiltonianAction.tensor (G := b k) (X.action (.inr k)) (Y.action (.inl k))

/-- A point acts diagonally. -/
theorem middleAction_act (k : κ) (g : (b k).Point) :
    (middleAction X Y k).act g = diagonalAct X Y k g :=
  HamiltonianAction.tensor_act _ _ g

/-- Two middle groups commute. -/
theorem middleAction_comm (k l : κ) (h : k ≠ l) (g : (b k).Point) (g' : (b l).Point)
    (z : X.carrier ⊗[ℂ] Y.carrier) : (middleAction X Y k).act g ((middleAction X Y l).act g' z) =
      (middleAction X Y l).act g' ((middleAction X Y k).act g z) := by
  rw [middleAction_act, middleAction_act]
  exact map_map_comm (X.act_comm (.inr k) (.inr l) (fun e ↦ h (Sum.inr_injective e)) g g')
    (Y.act_comm (.inl k) (.inl l) (fun e ↦ h (Sum.inl_injective e)) g g') z

/-- The comoment maps of the middle groups lie in the moment ideal. -/
theorem comoment_mem_momentIdeal (k : κ) (ξ : (b k).LieAlg) :
    (middleAction X Y k).comoment ξ ∈ momentIdeal X Y :=
  Ideal.subset_span ⟨⟨k, ξ⟩, rfl⟩

/-- A map of the product that moves the comoment maps of the middle groups within the moment ideal
preserves the ideal. -/
theorem map_mem_momentIdeal {f : X.carrier ⊗[ℂ] Y.carrier →ₐ[ℂ] X.carrier ⊗[ℂ] Y.carrier}
    (hf : ∀ k ξ, f ((middleAction X Y k).comoment ξ) ∈ momentIdeal X Y)
    {z : X.carrier ⊗[ℂ] Y.carrier} (hz : z ∈ momentIdeal X Y) : f z ∈ momentIdeal X Y :=
  (Ideal.span_le.2 (Set.range_subset_iff.2 fun p ↦ hf p.1 p.2) :
    momentIdeal X Y ≤ (momentIdeal X Y).comap f) hz

/-- The middle groups preserve the moment ideal. -/
theorem diagonalAct_mem_momentIdeal (k : κ) (g : (b k).Point) {z : X.carrier ⊗[ℂ] Y.carrier}
    (hz : z ∈ momentIdeal X Y) : diagonalAct X Y k g z ∈ momentIdeal X Y := by
  refine map_mem_momentIdeal (fun l ξ ↦ ?_) hz
  rcases eq_or_ne k l with rfl | h
  · rw [← middleAction_act, HamiltonianAction.act_comoment_adjoint]
    exact comoment_mem_momentIdeal k _
  · rw [show diagonalAct X Y k g ((middleAction X Y l).comoment ξ) =
      (middleAction X Y l).comoment ξ from (map_add (diagonalAct X Y k g) _ _).trans
        (congrArg₂ (· + ·)
          (congrArg₂ (· ⊗ₜ[ℂ] ·) (X.act_comoment (.inr k) (.inr l)
            (fun e ↦ h (Sum.inr_injective e)) g ξ) (map_one ((Y.action (.inl k)).act g)))
          (congrArg₂ (· ⊗ₜ[ℂ] ·) (map_one ((X.action (.inr k)).act g))
            (Y.act_comoment (.inl k) (.inl l) (fun e ↦ h (Sum.inl_injective e)) g ξ)))]
    exact comoment_mem_momentIdeal l ξ

/-- The remaining groups preserve the functions that vanish on the zero locus. -/
theorem outer_act_mem_radical (s : ι ⊕ ν) (g : (Sum.elim a c s).Point)
    {z : X.carrier ⊗[ℂ] Y.carrier} (hz : z ∈ (momentIdeal X Y).radical) :
    ((outer X Y).action s).act g z ∈ (momentIdeal X Y).radical := by
  refine map_mem_radical _ (fun w hw ↦ map_mem_momentIdeal (fun k ξ ↦ ?_) hw) hz
  suffices h : ((outer X Y).action s).act g ((middleAction X Y k).comoment ξ) =
      (middleAction X Y k).comoment ξ by
    rw [h]
    exact comoment_mem_momentIdeal k ξ
  rcases s with i | m
  · exact (map_add _ _ _).trans (congrArg₂ (· + ·)
      ((HamiltonianAction.act_extendLeft (X.action (.inl i)) g _ _).trans
        (congrArg (· ⊗ₜ[ℂ] _) (X.act_comoment (.inl i) (.inr k) Sum.inl_ne_inr g ξ)))
      ((HamiltonianAction.act_extendLeft (X.action (.inl i)) g _ _).trans
        (congrArg (· ⊗ₜ[ℂ] _) (map_one ((X.action (.inl i)).act g)))))
  · exact (map_add _ _ _).trans (congrArg₂ (· + ·)
      ((HamiltonianAction.act_extendRight (Y.action (.inr m)) g _ _).trans
        (congrArg (_ ⊗ₜ[ℂ] ·) (map_one ((Y.action (.inr m)).act g))))
      ((HamiltonianAction.act_extendRight (Y.action (.inr m)) g _ _).trans
        (congrArg (_ ⊗ₜ[ℂ] ·) (Y.act_comoment (.inr m) (.inl k) Sum.inr_ne_inl g ξ))))

/-- The remaining groups commute with the middle ones. -/
theorem diagonalAct_outer_act (s : ι ⊕ ν) (g : (Sum.elim a c s).Point) (k : κ) (h : (b k).Point)
    (z : X.carrier ⊗[ℂ] Y.carrier) : diagonalAct X Y k h (((outer X Y).action s).act g z) =
      ((outer X Y).action s).act g (diagonalAct X Y k h z) := by
  rcases s with i | m
  · exact outer_act_inl (X := X) (Y := Y) i g ▸ map_map_comm (g := (Y.action (.inl k)).act h)
      (g' := AlgHom.id ℂ Y.carrier) (X.act_comm (.inr k) (.inl i) Sum.inr_ne_inl h g)
        (fun _ ↦ rfl) z
  · exact outer_act_inr (X := X) (Y := Y) m g ▸ map_map_comm (f := (X.action (.inr k)).act h)
      (f' := AlgHom.id ℂ X.carrier) (fun _ ↦ rfl)
        (Y.act_comm (.inl k) (.inr m) Sum.inl_ne_inr h g) z

/-- The middle groups fix the comoment maps of the remaining ones. -/
theorem diagonalAct_outer_comoment : ∀ s ξ k g,
    diagonalAct X Y k g (((outer X Y).action s).comoment ξ) = ((outer X Y).action s).comoment ξ
  | .inl i, ξ, k, g => congrArg₂ (· ⊗ₜ[ℂ] ·)
      (X.act_comoment (.inr k) (.inl i) Sum.inr_ne_inl g ξ) (map_one ((Y.action (.inl k)).act g))
  | .inr m, ξ, k, g => congrArg₂ (· ⊗ₜ[ℂ] ·) (map_one ((X.action (.inr k)).act g))
      (Y.act_comoment (.inl k) (.inr m) Sum.inl_ne_inr g ξ)

/-- The functions fixed by the middle groups. -/
theorem mem_invariantsModulo_bot {z : X.carrier ⊗[ℂ] Y.carrier} :
    z ∈ invariantsModulo X Y ⊥ ↔ ∀ k g, diagonalAct X Y k g z = z :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ sub_eq_zero

/-- Functions fixed by the middle groups have a fixed bracket. -/
theorem diagonalAct_bracket {z w : X.carrier ⊗[ℂ] Y.carrier} {k : κ} {g : (b k).Point}
    (hz : diagonalAct X Y k g z = z) (hw : diagonalAct X Y k g w = w) :
    diagonalAct X Y k g ((X.poisson.tensorProduct Y.poisson).bracket z w) =
      (X.poisson.tensorProduct Y.poisson).bracket z w := by
  rw [← middleAction_act, HamiltonianAction.act_bracket_apply, middleAction_act, hz, hw]

section Smooth

variable [∀ k, Algebra.Smooth ℂ (b k).functions]

/-- A function invariant modulo the moment ideal brackets the ideal into itself. -/
theorem bracket_mem_momentIdeal {z w : X.carrier ⊗[ℂ] Y.carrier}
    (hz : z ∈ invariantsModulo X Y (momentIdeal X Y)) (hw : w ∈ momentIdeal X Y) :
    (X.poisson.tensorProduct Y.poisson).bracket z w ∈ momentIdeal X Y := by
  refine (X.poisson.tensorProduct Y.poisson).bracket_mem_span ?_ hw
  rintro _ ⟨⟨k, ξ⟩, rfl⟩
  have h := reynolds_sub_smul_mem (middleAction X Y k)
    (HopfAlgebra.PointDerivation.toForm ℂ (b k).functions ξ)
    (W := (momentIdeal X Y).restrictScalars ℂ) (x := z) fun g ↦ by
      rw [middleAction_act]
      exact hz k g
  rw [HopfAlgebra.PointDerivation.toForm_one, zero_smul, sub_zero] at h
  rw [PoissonAlgebra.bracket_swap]
  exact neg_mem ((middleAction X Y k).bracket_comoment_eq_infinitesimal ξ z ▸ h)

variable [Finite κ] {μ : ∀ k, (b k).functions →ₗ[ℂ] ℂ}

/-- A projection onto the functions fixed by the middle groups. -/
theorem exists_middleAveraging (hμ : ∀ k, IsNormalizedIntegral (μ k))
    {S : Subalgebra ℂ (X.carrier ⊗[ℂ] Y.carrier)}
    (hS : ∀ z, z ∈ S ↔ ∀ k g, diagonalAct X Y k g z = z) :
    ∃ R : X.carrier ⊗[ℂ] Y.carrier → X.carrier ⊗[ℂ] Y.carrier, (∀ z, R z ∈ S) ∧
      (∀ z ∈ invariantsModulo X Y (momentIdeal X Y), R z - z ∈ momentIdeal X Y) ∧
      ∀ z ∈ invariantsModulo X Y (momentIdeal X Y).radical,
        R z - z ∈ (momentIdeal X Y).radical := by
  obtain ⟨R, hR, -, -, hR'⟩ := exists_averaging (d := middleAction X Y) hμ middleAction_comm
    (S := S) fun z ↦ by simp only [hS, middleAction_act]
  simp only [middleAction_act] at hR'
  exact ⟨R, hR, fun z ↦ hR' ((momentIdeal X Y).restrictScalars ℂ)
    (fun k g _ ↦ diagonalAct_mem_momentIdeal k g) z, fun z ↦
      hR' ((momentIdeal X Y).radical.restrictScalars ℂ) (fun k g _ ↦
        map_mem_radical _ fun _ ↦ diagonalAct_mem_momentIdeal k g) z⟩

omit [∀ k, Algebra.Smooth ℂ (b k).functions] [Finite κ] in
/-- The functions fixed by the middle groups are invariant modulo every ideal. -/
theorem fixed_le_invariantsModulo {S : Subalgebra ℂ (X.carrier ⊗[ℂ] Y.carrier)}
    (hS : ∀ z, z ∈ S ↔ ∀ k g, diagonalAct X Y k g z = z)
    (I : Ideal (X.carrier ⊗[ℂ] Y.carrier)) : S ≤ invariantsModulo X Y I := fun s hs k g ↦ by
  rw [(hS s).1 hs, sub_self]
  exact I.zero_mem

/-- A quotient of the functions invariant modulo the ideal of the zero locus is one of those that the
middle groups fix. -/
theorem isSubquotient_fixed (hμ : ∀ k, IsNormalizedIntegral (μ k))
    {S : Subalgebra ℂ (X.carrier ⊗[ℂ] Y.carrier)}
    (hS : ∀ z, z ∈ S ↔ ∀ k g, diagonalAct X Y k g z = z)
    {π : invariantsModulo X Y (momentIdeal X Y).radical →ₐ[ℂ] Z.carrier}
    (h : IsSubquotient (outer X Y) Z (momentIdeal X Y).radical
      (invariantsModulo X Y (momentIdeal X Y)) π) :
    IsSubquotient (outer X Y) Z (momentIdeal X Y).radical S
      (π.comp (Subalgebra.inclusion (fixed_le_invariantsModulo hS _))) := by
  obtain ⟨R, hR, hRJ, hRI⟩ := exists_middleAveraging hμ hS
  exact h.restrict (fixed_le_invariantsModulo hS _) (fixed_le_invariantsModulo hS _)
    (fun z hz ↦ ⟨R z, hR z, hRI z hz⟩)
    (fun x hx y hy ↦ (hS _).2 fun k g ↦
      diagonalAct_bracket ((hS x).1 hx k g) ((hS y).1 hy k g))
    (fun s g x hx ↦ (hS _).2 fun k h ↦
      (diagonalAct_outer_act s g k h x).trans (congrArg _ ((hS x).1 hx k h)))
    fun s ξ ↦ (hS _).2 (diagonalAct_outer_comoment s ξ)

/-- A quotient of the functions that the middle groups fix extends to those invariant modulo the ideal
of the zero locus. -/
theorem exists_isSubquotient_of_fixed (hμ : ∀ k, IsNormalizedIntegral (μ k))
    {S : Subalgebra ℂ (X.carrier ⊗[ℂ] Y.carrier)}
    (hS : ∀ z, z ∈ S ↔ ∀ k g, diagonalAct X Y k g z = z) {π : S →ₐ[ℂ] Z.carrier}
    (h : IsSubquotient (outer X Y) Z (momentIdeal X Y).radical S π) :
    ∃ σ : invariantsModulo X Y (momentIdeal X Y).radical →ₐ[ℂ] Z.carrier,
      IsSubquotient (outer X Y) Z (momentIdeal X Y).radical
        (invariantsModulo X Y (momentIdeal X Y)) σ ∧
      ∀ z m, m.1 - z.1 ∈ (momentIdeal X Y).radical → σ z = π m := by
  obtain ⟨R, hR, hRJ, hRI⟩ := exists_middleAveraging hμ hS
  have hfix := fixed_le_invariantsModulo hS
  refine h.exists_extension (hfix _)
    (fun z ↦ ⟨fun hz ↦ ⟨R z, hR z, hRI z hz⟩, fun ⟨s, hs, hsz⟩ k g ↦ ?_⟩) outer_act_mem_radical
      fun z hz w hw ↦ ⟨R z, hR z, R w, hR w, Ideal.le_radical (hRJ z hz),
        Ideal.le_radical (hRJ w hw), Ideal.le_radical ?_⟩
  · have := sub_mem hsz (map_mem_radical _ (fun _ ↦ diagonalAct_mem_momentIdeal k g) hsz)
    rwa [map_sub, (hS s).1 hs, sub_sub_sub_cancel_left] at this
  · have := sub_mem (bracket_mem_momentIdeal (hfix _ (hR z)) (hRJ w hw))
      (bracket_mem_momentIdeal hw (hRJ z hz))
    rwa [map_sub, map_sub, PoissonAlgebra.bracket_swap _ w (R z), PoissonAlgebra.bracket_swap _ w z,
      ← neg_sub', neg_sub, sub_sub, add_sub_cancel] at this

/-- Over middle groups with normalised integrals, the composite through the reduced zero locus is
the quotient of the functions fixed by these groups by those that vanish on the locus. -/
theorem isReducedComposite_iff_fixed (hμ : ∀ k, IsNormalizedIntegral (μ k))
    {S : Subalgebra ℂ (X.carrier ⊗[ℂ] Y.carrier)}
    (hS : ∀ z, z ∈ S ↔ ∀ k g, diagonalAct X Y k g z = z) :
    IsReducedComposite X Y Z ↔ ∃ π : S →ₐ[ℂ] Z.carrier,
      IsSubquotient (outer X Y) Z (momentIdeal X Y).radical S π :=
  isReducedComposite_iff.trans ⟨fun ⟨_, h⟩ ↦ ⟨_, isSubquotient_fixed hμ hS h⟩,
    fun ⟨_, h⟩ ↦ (exists_isSubquotient_of_fixed hμ hS h).imp fun _ ↦ And.left⟩

/-- Over middle groups with normalised integrals the composite through the reduced zero locus
exists. -/
theorem exists_isReducedComposite [∀ i, Algebra.Smooth ℂ (a i).functions]
    [∀ m, Algebra.Smooth ℂ (c m).functions] (hμ : ∀ k, IsNormalizedIntegral (μ k))
    (X : HamiltonianAlgebra (Sum.elim a b)) (Y : HamiltonianAlgebra (Sum.elim b c)) :
    ∃ Z, IsReducedComposite X Y Z := by
  have : ∀ s, Algebra.Smooth ℂ (Sum.elim a c s).functions := by
    rintro (i | m)
    exacts [inferInstanceAs (Algebra.Smooth ℂ (a i).functions),
      inferInstanceAs (Algebra.Smooth ℂ (c m).functions)]
  have hS := fun z ↦ mem_invariantsModulo_bot (X := X) (Y := Y) (z := z)
  obtain ⟨Z, π, h⟩ := exists_isSubquotient (outer X Y) (S := invariantsModulo X Y ⊥)
    (I := (momentIdeal X Y).radical)
    (fun x hx y hy ↦ (hS _).2 fun k g ↦ diagonalAct_bracket ((hS x).1 hx k g) ((hS y).1 hy k g))
    (fun s g x hx ↦ (hS _).2 fun k h ↦
      (diagonalAct_outer_act s g k h x).trans (congrArg _ ((hS x).1 hx k h)))
    (fun s ξ ↦ (hS _).2 (diagonalAct_outer_comoment s ξ))
    (fun x hx y hy ↦ mem_radical_of_derivation (Derivation.mk'
      ((X.poisson.tensorProduct Y.poisson).bracket x) fun u v ↦ by
        rw [PoissonAlgebra.leibniz, smul_eq_mul, smul_eq_mul]; ring)
      (fun _ ↦ bracket_mem_momentIdeal fun k g ↦ bot_le (a := momentIdeal X Y) (hx k g)) hy)
    outer_act_mem_radical
  exact ⟨Z, (isReducedComposite_iff_fixed hμ hS).2 ⟨π, h⟩⟩

end Smooth

end FurtherNotions.Hamiltonian
