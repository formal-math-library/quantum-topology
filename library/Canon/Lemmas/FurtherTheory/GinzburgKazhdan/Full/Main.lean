/-
The lattices of representations over a Kostant slice are full.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Extremal.Top
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Full.Criterion
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Full.Families
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Full.Generators
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Full.Invariants
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Full.Spanning

/-!
# The lattices of representations are full

Let `(h, e, f)` be a principal triple with `h` in the Lie algebra of a torus, and let `M` be an
irreducible representation of lowest weight `m`.  Its lattice over the Kostant slice has the
extremal form `p`, an eigenform for the character of `m`.  The equivariant polynomial maps from a
representation `V` to `M` give maps of the lattices, and their composites with `p` are a basis of
the eigenforms of the lattice of `V` for this character; and those from `M` to `M` give all the
multiples of `p` that the stabiliser of `m` allows.  As a conjugate of `p` is the top component of a
constant form, the lattice of `V` is full.

## Main results

* `FurtherTheory.GinzburgKazhdan.isFull_lattice`: the lattices are full.
-/

noncomputable section

open CategoryTheory ComplexAlgebraicGroup HopfAlgebra LieAlgebra Module SatakeCategory WithConv

namespace FurtherTheory.GinzburgKazhdan

open KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : ComplexAlgebraicGroup} [IsSemisimple ℂ G.LieAlg]
  [ConnectedSpace (PrimeSpectrum G.functions)] {X : Type} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {φ : G.functions →ₐc[ℂ] AddMonoidAlgebra ℂ X} {ι Y : Type*} [AddCommGroup Y]
  [Finite ι] {R : RootDatum ι X Y} [R.IsReduced] {F : RootDecomposition φ R} {b : R.Base}
  {y : PointDerivation ℂ (AddMonoidAlgebra ℂ X)} {e f : G.LieAlg} (hF : IsPrincipalFrame F b y e)
  (hehf : IsPrincipalSl2Triple e (PointDerivation.map φ y) f)
  (hS : HasAbelianCentralisers (kostantSlice hehf))

section Lowest

variable {M : FDComod ℂ G.functions} [Simple M] {m : X} {x : M} {ψ : M →ₗ[ℂ] ℂ}
  (hψ : IsLowestForm φ y m x ψ)

include hψ

/-- **The eigenforms for the lowest weight of an irreducible representation**: on the lattice of any
representation they are combinations of composites with the extremal form, which have dual
elements. -/
theorem exists_pullForm_extremalForm_dual (V : FDComod ℂ G.functions) :
    ∃ (r : ℕ) (Φ : Fin r → Lattice hS V →ₗ[CentraliserAlgebra (kostantSlice hehf)] Lattice hS M)
      (T : Fin r → Lattice hS V →₀ CartanRing hehf φ),
      (∀ j l, ((T j).sum fun c a ↦ a * pullForm (Φ l) (extremalForm hF hehf hS ψ) c) =
        if j = l then 1 else 0) ∧
      ∀ α ∈ eigenforms (Lattice hS V) (character hehf φ (weightVector F m)), ∀ c,
        α c = ∑ j, ((T j).sum fun c a ↦ a * α c) *
          pullForm (Φ j) (extremalForm hF hehf hS ψ) c := by
  have hψ0 : ψ ≠ 0 := fun h ↦ by simpa [h] using hψ.apply_eq_one
  obtain ⟨a, ha⟩ : ∃ a : Fin (finrank ℂ (weightFunctionals φ V m)) → weightFunctionals φ V m,
    LinearIndependent ℂ a := ⟨_, (finBasis ℂ _).linearIndependent⟩
  obtain ⟨n, A, hA, hlin⟩ := hF.exists_equivariant_linearIndependent hψ0
    hψ.apply_lieAction_eq_zero hψ.apply_lieAction_map (ha.map' _ (Submodule.ker_subtype _))
    fun j ↦ (a j).2
  obtain ⟨Φ, t, ht, hΦt⟩ := exists_pullForm_extremalForm_eq hF hehf hS
    (hψ.apply_lieAction_map y) hA hlin
  exact ⟨_, Φ, exists_forall_eq_sum hF hehf hS rfl
    (fun j ↦ pullForm_mem_eigenforms (Φ j) (extremalForm_mem_eigenforms hF hehf hS
      hψ.apply_lieAction_eq_zero hψ.apply_lieAction_map)) ht hΦt⟩

/-- **The multiples of the extremal form** by the functions that the stabiliser of the weight fixes
are composites with endomorphisms of the lattice. -/
theorem exists_extremalForm_eq_mul_of_forall_smul_eq {q : CartanRing hehf φ}
    (hq : ∀ w : torusWeylGroup φ, w • weightVector F m = weightVector F m → w • q = q) :
    ∃ Ψ : Lattice hS M →ₗ[CentraliserAlgebra (kostantSlice hehf)] Lattice hS M,
      ∀ c, extremalForm hF hehf hS ψ (Ψ c) = q * extremalForm hF hehf hS ψ c := by
  have hψ0 : ψ ≠ 0 := fun h ↦ by simpa [h] using hψ.apply_eq_one
  obtain ⟨N, A, hA, h⟩ := hF.exists_equivariant_of_invariant hψ0 hψ.apply_lieAction_eq_zero
    hψ.apply_lieAction_map (q := fun x ↦ CartanRing.eval x q) q.2 fun w hw hm z ↦ by
      have h1 : (⟨w, hw⟩ : torusWeylGroup φ) • weightVector F m = weightVector F m :=
        sub_eq_zero.1 (torusKilling_separatingLeft F _ fun z ↦ by
          have h2 := torusKilling_smul_smul (φ := φ) ⟨w, hw⟩ (weightVector F m)
            ((⟨w, hw⟩ : torusWeylGroup φ)⁻¹ • z)
          rw [smul_inv_smul, torusKilling_weightVector, ← hm] at h2
          rw [map_sub, LinearMap.sub_apply, h2, torusKilling_weightVector, sub_eq_zero]
          exact congrArg (characterDifferential m) (smul_inv_smul (⟨w, hw⟩ : torusWeylGroup φ) z))
      conv_lhs => rw [← hq _ h1, CartanRing.eval_smul]
      exact congrArg (CartanRing.eval · q) (inv_smul_smul (⟨w, hw⟩ : torusWeylGroup φ) z)
  exact exists_extremalForm_eq_mul hF hehf hS hA h

end Lowest

variable [Fintype (torusWeylGroup φ)] {c : X}
  {S : WeightSystem (SliceRing (kostantSlice hehf)) (CartanRing hehf φ)
    (CentraliserAlgebra (kostantSlice hehf)) (torusWeylGroup φ) (DominantCoset b c)}
  (hchar : ∀ i, S.char i = character hehf φ (weightVector F i.1))
  (hdenom : ∀ i, S.denom i = ∏ᶠ a, CartanRing.linear hehf φ (characterDifferential (R.root a)) ^
    (R.coroot' a i.1).toNat)

include hF hchar hdenom in
/-- **The lattices of representations over a Kostant slice are full.** -/
theorem isFull_lattice (T : TriangularFrame φ b) (V : FDComod ℂ G.functions) :
    S.IsFull (Lattice hS V) := by
  have := Fintype.ofFinite ι
  have := isReduced_flip (P := R)
  choose M hM v hv hv0 using fun i : DominantCoset b c ↦ T.exists_simple_of_dominant i.2.1
  choose σ hσ m x ψ hm hψ using fun i ↦ exists_isLowestForm hF (hv i) (hv0 i)
  choose w hw using fun i ↦ exists_smul_weightVector_eq F b (hσ i)
  have hw (i) : w i • weightVector F (m i) = weightVector F i.1 :=
    (hw i (m i)).trans (congrArg (weightVector F) (hm i))
  choose z hz using fun i ↦
    exists_hasTop_extremalForm hF hehf hS hchar hdenom (hψ i) (hw i) (hv i) (hv0 i)
  choose r Φ T hT using fun i ↦ exists_pullForm_extremalForm_dual hF hehf hS (hψ i) V
  refine S.isFull_of_forall_exists_conj (fun n hn ↦ ?_) fun i ↦ ⟨Lattice hS (M i), inferInstance,
    inferInstance, inferInstance, inferInstance, w i, character hehf φ (weightVector F (m i)),
    extremalForm hF hehf hS (ψ i), z i, r i, Φ i, T i, ?_, hz i, fun q hq ↦ ?_, hT i⟩
  · rw [← map_natCast (algebraMap ℂ (CartanRing hehf φ))]
    exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 hn)).map _
  · rw [conjChar_character, hw, hchar]
  · exact exists_extremalForm_eq_mul_of_forall_smul_eq hF hehf hS (hψ i) fun w hw ↦
      hq w (by rw [conjChar_character, hw])

end FurtherTheory.GinzburgKazhdan
