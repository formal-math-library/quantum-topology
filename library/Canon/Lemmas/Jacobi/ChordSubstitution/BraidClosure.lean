/-
The substitution for chords and the closures of braids.
-/
import Canon.Lemmas.Jacobi.ChordSubstitution.UnknotCrossing
import Canon.Lemmas.StrandChord.ClosureGlue
import Canon.Lemmas.StrandChord.Substitution.Glue
import Canon.Lemmas.StrandChord.Substitution.Twist
import Canon.Lemmas.StrandChord.BraidRep
import Canon.Lemmas.RingTheory.GradedCompletionSum

/-!
# The substitution for chords and the closures of braids

The substitution of `a` for chords commutes with cabling, so it sends the representation of the
braid group that an associator `Ψ` defines to the one of the images of `Ψ` and of `exp (t₁₂/2)`.
It commutes with gluing, so once it is known on the closures of one strand it is known on the
closures of all braids that close to knots.

## Main definitions

* `Jacobi.braidClosure`: a series on strands, closed along a permutation and read as closed Jacobi
  diagrams.

## Main results

* `StrandChord.left_braidRepOfPair_eq_subst`: the representation of the substituted pair.
* `Jacobi.map_braidClosure`: a map that is the substitution on the closures of one strand is so on
  the closures along one cycle.
-/

noncomputable section

namespace StrandChord

open CompletedChordAlgebra Braid

variable {R : Type*} [Field R] [CharZero R] {a : CompletedChordAlgebra R (Fin 2)}

omit [CharZero R] in
/-- The substitution on units commutes with cabling. -/
theorem map_subst_pullU {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ]
    (h : IsChordValue a) (f : κ → Option ι) (x : (CompletedChordAlgebra R ι)ˣ) :
    Units.map (subst (ι := κ) h).toMonoidHom (pullU R f x) =
      pullU R f (Units.map (subst (ι := ι) h).toMonoidHom x) :=
  Units.ext (pull_subst h f x.val).symm

omit [CharZero R] in
/-- The substitution sends a braiding pair to a braiding pair. -/
theorem IsBraidingPair.map_subst {Φ : (CompletedChordAlgebra R (Fin 3))ˣ}
    {r : (CompletedChordAlgebra R (Fin 2))ˣ} (hP : IsBraidingPair R Φ r) (h : IsChordValue a) :
    IsBraidingPair R (Units.map (subst (ι := Fin 3) h).toMonoidHom Φ)
      (Units.map (subst (ι := Fin 2) h).toMonoidHom r) where
  pentagon := by
    simpa only [map_mul, map_subst_pullU] using
      congrArg (Units.map (subst (ι := Fin 4) h).toMonoidHom) hP.pentagon
  hexagon := by
    simpa only [map_mul, map_subst_pullU] using
      congrArg (Units.map (subst (ι := Fin 3) h).toMonoidHom) hP.hexagon
  symm := by rw [← map_subst_pullU, hP.symm]

/-- **The representation of a substituted pair.**  When a braiding pair is the image of an
associator and of `exp (t₁₂/2)` under the substitution, the image of every braid is the image
under the substitution. -/
theorem left_braidRepOfPair_eq_subst {Ψ : CompletedChordAlgebra R (Fin 3)}
    (h : IsChordValue a) (hΨ : IsAssociator R Ψ) {Φ : (CompletedChordAlgebra R (Fin 3))ˣ}
    {r : (CompletedChordAlgebra R (Fin 2))ˣ} (hP : IsBraidingPair R Φ r)
    (hΦ : Φ.val = subst h Ψ) (hr : r.val = subst h (rMatrix R (0 : Fin 2) 1).val) (n : ℕ)
    (β : BraidGroup n) :
    ((braidRepOfPair hP n β).left).val = subst h ((braidRep hΨ n β).left).val := by
  let T := Units.map (subst (ι := Fin n) h).toMonoidHom
  have hT : ∀ τ, T.comp (permAut R (Fin n) τ).toMonoidHom =
      (permAut R (Fin n) (MonoidHom.id (Equiv.Perm (Fin n)) τ)).toMonoidHom.comp T := fun τ => by
    refine MonoidHom.ext fun x => ?_
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, permAut_apply, MonoidHom.id_apply]
    exact map_subst_pullU h _ x
  let F := SemidirectProduct.map T (MonoidHom.id (Equiv.Perm (Fin n))) hT
  have key : F.comp (braidRep hΨ n) = braidRepOfPair hP n := by
    refine BraidGroup.hom_ext fun i => ?_
    rw [MonoidHom.comp_apply, braidRepOfPair_σ]
    unfold braidRep
    rw [braidRepOfPair_σ]
    unfold BraidRep.gen
    simp only [map_mul, map_inv, F, T, SemidirectProduct.map_inl, SemidirectProduct.map_inr,
      MonoidHom.id_apply, map_subst_pullU]
    rw [show Units.map (subst (ι := Fin 3) h).toMonoidHom hΨ.unit = Φ from Units.ext hΦ.symm,
      show Units.map (subst (ι := Fin 2) h).toMonoidHom (rMatrix R (0 : Fin 2) 1) = r from
        Units.ext hr.symm]
  rw [← key]
  rfl

end StrandChord

namespace Jacobi

open StrandChord CompletedChordAlgebra TangleSpace GradedCompletion

variable (k : Type*) [Field k] [CharZero k] {n : ℕ}

/-- A series of chord diagrams on `n` strands, closed along a permutation from a base strand and
read as a series of closed Jacobi diagrams. -/
def braidClosure (s : Equiv.Perm (Fin n)) (x₀ : Fin n) : CompletedChordAlgebra k (Fin n) →ₗ[k]
    GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle)) :=
  mapL (ofChordSpace k ∘ₗ ChordAlgebra.closurePerm k s x₀) fun d _ hx =>
    ofChordSpace_mem_degreePart k d _ (ChordAlgebra.closure_mem_degree k _ hx)

/-- The terms of the closure along a permutation. -/
theorem component_braidClosure (s : Equiv.Perm (Fin n)) (x₀ : Fin n)
    (x : CompletedChordAlgebra k (Fin n)) (d : ℕ) :
    component _ d (braidClosure k s x₀ x) = ofChordSpace k (ChordAlgebra.closurePerm k s x₀
      (component (ChordAlgebra.degreePart k (Fin n)) d x)) :=
  component_mapL _ _ d x

variable {k}

/-- The closure of one crossing is a closure along the exchange of two strands. -/
theorem crossingClosure_eq_braidClosure (a : CompletedChordAlgebra k (Fin 2))
    (y : CompletedChordAlgebra k (Fin 1)) :
    crossingClosure k a y =
      braidClosure k (finRotate 2) 0 (a * pull k (fun _ : Fin 2 => some (0 : Fin 1)) y) :=
  GradedCompletion.ext fun d => by rw [component_crossingClosure, component_braidClosure]

/-- On one strand the closure along the identity is the closure. -/
theorem braidClosure_one (y : CompletedChordAlgebra k (Fin 1)) :
    braidClosure k (1 : Equiv.Perm (Fin 1)) 0 y = closedOfStrand k y :=
  GradedCompletion.ext fun d => by
    rw [component_braidClosure, component_closedOfStrand, ChordAlgebra.closurePerm_one_fin_one]

/-- The closure along one cycle is the closure of one strand after gluing. -/
theorem exists_braidClosure_eq_closedOfStrand_glue {s : Equiv.Perm (Fin n)} {x₀ : Fin n}
    (hs : ∀ a, a ∈ List.iterate (⇑s⁻¹) x₀ (Fintype.card (Fin n))) :
    ∃ p : Fin n → Fin 1 × ℕ, Function.Injective p ∧ ∀ X,
      braidClosure k s x₀ X = closedOfStrand k (glue k p (fun _ => false) X) := by
  let o := List.iterate (⇑s⁻¹) x₀ (Fintype.card (Fin n))
  have hlt : ∀ a, o.idxOf a < o.length := fun a => List.idxOf_lt_length_of_mem (hs a)
  have hp : Function.Injective fun a => ((0 : Fin 1), o.length - o.idxOf a) := fun a b hab => by
    refine (List.idxOf_inj (hs a)).1 ?_
    have := (Prod.mk.inj hab).2
    have := hlt a
    have := hlt b
    show o.idxOf a = o.idxOf b
    omega
  refine ⟨_, hp, fun X => GradedCompletion.ext fun d => ?_⟩
  rw [component_braidClosure, component_closedOfStrand, component_glue]
  refine congrArg (ofChordSpace k) (Eq.symm ?_)
  exact ChordAlgebra.closure_glue k hp hs (fun t => by simp [Fin.fin_one_eq_zero t])
    (fun a b hab => Or.inr ⟨rfl, Nat.sub_lt_sub_left (hab.trans (hlt b)) hab⟩) _

/-- **The closures along one cycle.**  A map that sends the closure of every series on one strand
to the closure of its substitution does so for the closures along one cycle of any number of
strands. -/
theorem map_braidClosure {a : CompletedChordAlgebra k (Fin 2)} (h : IsChordValue a)
    {Φ : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle)) →ₗ[k]
      GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle))}
    (hΦ : ∀ y, Φ (closedOfStrand k y) = closedOfStrand k (subst h y))
    {s : Equiv.Perm (Fin n)} {x₀ : Fin n}
    (hs : ∀ a, a ∈ List.iterate (⇑s⁻¹) x₀ (Fintype.card (Fin n)))
    (X : CompletedChordAlgebra k (Fin n)) :
    Φ (braidClosure k s x₀ X) = braidClosure k s x₀ (subst h X) := by
  obtain ⟨p, hp, hX⟩ := exists_braidClosure_eq_closedOfStrand_glue (k := k) hs
  rw [hX, hX, hΦ, glue_subst h hp]

/-- Closing one strand is multiplicative. -/
theorem closedOfStrand_mul (x y : CompletedChordAlgebra k (Fin 1)) :
    closedOfStrand k (x * y) = closedOfStrand k x * closedOfStrand k y := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_closedOfStrand, component_mul, component_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ofChordSpace_closure_mul, component_closedOfStrand, component_closedOfStrand]

/-- Closing one strand keeps the unit. -/
theorem closedOfStrand_one : closedOfStrand k (1 : CompletedChordAlgebra k (Fin 1)) = 1 := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_closedOfStrand, component_one, component_one]
  split_ifs
  · exact ofChordSpace_closure_one k
  · rw [map_zero, map_zero]

/-- Closing one strand commutes with the exponential. -/
theorem closedOfStrand_exp {x : CompletedChordAlgebra k (Fin 1)}
    (hx : component (ChordAlgebra.degreePart k (Fin 1)) 0 x = 0) :
    closedOfStrand k (exp x) = exp (closedOfStrand k x) :=
  map_exp_of_filtered closedOfStrand_one closedOfStrand_mul
    (fun _ _ hy => mem_degreeGE.mpr fun d hd => by
      rw [component_closedOfStrand, mem_degreeGE.mp hy d hd, map_zero, map_zero]) hx

/-- Closing one strand is injective. -/
theorem closedOfStrand_injective : Function.Injective (closedOfStrand k) := fun x y hxy =>
  GradedCompletion.ext fun d => injective_ofChordSpace_closure
    ((component_closedOfStrand k d x).symm.trans
      ((congrArg (component _ d) hxy).trans (component_closedOfStrand k d y)))

variable {a : CompletedChordAlgebra k (Fin 2)}
  {Φ : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle)) →ₗ[k]
    GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle))}

/-- The substitution commutes with the exponential. -/
theorem subst_exp {ι : Type*} [DecidableEq ι] (h : IsChordValue a)
    {x : CompletedChordAlgebra k ι} (hx : component (ChordAlgebra.degreePart k ι) 0 x = 0) :
    subst h (exp x) = exp (subst h x) :=
  map_exp_of_filtered (T := (subst h).toLinearMap) (map_one (subst h)) (map_mul (subst h))
    (fun _ _ => subst_mem_degreeGE h) hx

/-- The image of a closed series times the exponential of chords. -/
theorem map_closedOfStrand_mul_exp_chord (h : IsChordValue a)
    (hlink : ∀ y, Φ (closedOfStrand k y) = closedOfStrand k (subst h y))
    (c : k) (y : CompletedChordAlgebra k (Fin 1)) :
    Φ (closedOfStrand k y *
        exp (c • closedOfStrand k (ofDiagram k (StrandChord.Diagram.chord (0 : Fin 1) 0)))) =
      Φ (closedOfStrand k y) *
        exp (c • Φ (closedOfStrand k (ofDiagram k (StrandChord.Diagram.chord (0 : Fin 1) 0)))) := by
  have h0 : component (ChordAlgebra.degreePart k (Fin 1)) 0
      (c • ofDiagram k (StrandChord.Diagram.chord (0 : Fin 1) 0)) = 0 := by
    rw [map_smul, component_zero_ofDiagram_chord, smul_zero]
  have h0' : component (ChordAlgebra.degreePart k (Fin 1)) 0
      (subst h (c • ofDiagram k (StrandChord.Diagram.chord (0 : Fin 1) 0))) = 0 :=
    mem_degreeGE.mp (subst_mem_degreeGE h (mem_degreeGE.mpr fun e he => by
      rwa [Nat.lt_one_iff.mp he]) : _ ∈ degreeGE _ 1) 0 Nat.one_pos
  rw [← map_smul (closedOfStrand k), ← closedOfStrand_exp h0, ← closedOfStrand_mul, hlink, hlink,
    map_mul, closedOfStrand_mul, subst_exp h h0, closedOfStrand_exp h0', map_smul, map_smul, hlink]

end Jacobi

end
