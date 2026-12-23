/-
The core lemma of the invariance of minus and hat grid homology: a quasi-isomorphism of the
monomial models that respects the marked variables and the labelled bidegrees.
-/
import Canon.Lemmas.Grid.CountOpHomotopy
import Canon.Lemmas.Grid.MinusHatEquiv
import Canon.Lemmas.Grid.MinusQuasiIso
import Canon.Lemmas.Grid.SignedCountOp
import Canon.Lemmas.Homology.QuasiIsoPieces

/-!
# From a quasi-isomorphism of the monomial models to the same minus and hat homology

Let `G` and `G'` be grid diagrams with marked columns `m i`, `m' i` and numberings `e`, `e'` of
their components.  A linear map `φ` between the free modules on the generators `U^m x` of the two
diagrams that commutes or anticommutes with the differentials of the associated graded
complexes, carries the variable of `m i` to the variable of `m' i`, preserves the labelled
bidegrees and is bijective on homology gives the relation `Grid.Diagram.MinusHatEquiv`.

The minus half is `Grid.Diagram.exists_minusHomology_addEquiv_of_quasiIso`.  For the hat half the
marked variables are set to zero one at a time
(`MonomialGenerators.quasiIsoOn_killVars_comp`), and the resulting quasi-isomorphism is cut into
its homogeneous pieces (`MonomialGenerators.nonempty_pieceHomology_linearEquiv_of_quasiIsoOn`).

## Main definitions and results

* `Grid.Diagram.labelledDegree`: the bidegree of a generator, with the Alexander gradings
  indexed by the numbers of the components.
* `Grid.Diagram.minusHatEquiv_of_quasiIso`: the core lemma.
* `Grid.Diagram.minusHatEquiv_of_homotopyEquiv`: the core lemma for a homotopy equivalence up to
  signs.
-/

open MonomialGenerators SubquotientHomology

namespace Grid

namespace Diagram

variable {n n' l : ℕ} {k : Type*} [CommRing k]

/-- The bidegree of the generator `U^m x` of a grid diagram whose components are numbered by
`e`: its Maslov grading, and its Alexander gradings indexed by the numbers of the components. -/
def labelledDegree (G : Diagram n) (e : G.Component ≃ Fin l)
    (p : Equiv.Perm (Fin n) × (Fin n → ℕ)) : ℤ × (Fin l → ℚ) :=
  ((G.generatorDegree p).1, fun i => (G.generatorDegree p).2 (e.symm i))

/-- The generators of labelled bidegree `(d, s)` are those of bidegree `(d, s ∘ e)`. -/
theorem piece_labelledDegree (G : Diagram n) (e : G.Component ≃ Fin l) (Z : Finset (Fin n))
    (d : ℤ) (s : Fin l → ℚ) :
    piece k (G.labelledDegree e) Z (d, s) =
      piece k G.generatorDegree Z (d, fun c => s (e c)) := by
  unfold piece
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, labelledDegree, Prod.ext_iff, funext_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h c => ?_, fun h i => ?_⟩
  · rw [← h (e c), e.symm_apply_apply]
  · rw [h (e.symm i), e.apply_symm_apply]

/-- The homology of an endomorphism on the generators of labelled bidegree `(d, s)` is its
homology on the generators of bidegree `(d, s ∘ e)`. -/
theorem nonempty_pieceHomology_labelledDegree (G : Diagram n) (e : G.Component ≃ Fin l)
    (D : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k]
      ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k)) (Z : Finset (Fin n)) (d : ℤ)
    (s : Fin l → ℚ) :
    Nonempty (pieceHomology D (G.labelledDegree e) (-1, 0) Z (d, s) ≃ₗ[k]
      pieceHomology D G.generatorDegree (-1, 0) Z (d, fun c => s (e c))) := by
  have h1 : ((d, s) : ℤ × (Fin l → ℚ)) - (-1, 0) = (d + 1, s) := by
    refine Prod.ext ?_ ?_
    · simp
    · simp
  have h2 : ((d, fun c => s (e c)) : ℤ × (G.Component → ℚ)) - (-1, 0) =
      (d + 1, fun c => s (e c)) := by
    refine Prod.ext ?_ ?_
    · simp
    · simp
  unfold pieceHomology
  rw [h1, h2, piece_labelledDegree, piece_labelledDegree]
  exact ⟨LinearEquiv.refl k _⟩

/-- The differential of the associated graded complex with the variables of `Z` set to zero
lowers the Maslov grading by one and keeps the labelled Alexander gradings. -/
theorem blockedBoundary_mem_piece_labelledDegree (G : Diagram n) (e : G.Component ≃ Fin l)
    (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n)) (g : ℤ × (Fin l → ℚ))
    (c : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) (hc : c ∈ piece k (G.labelledDegree e) Z g) :
    G.blockedBoundary k S Z c ∈ piece k (G.labelledDegree e) Z (g + (-1, 0)) := by
  obtain ⟨d, s⟩ := g
  have h : ((d, s) : ℤ × (Fin l → ℚ)) + (-1, 0) = (d + -1, s) := by
    refine Prod.ext ?_ ?_
    · simp
    · simp
  rw [h, piece_labelledDegree]
  rw [piece_labelledDegree] at hc
  have key := G.blockedBoundary_mem_piece k S Z (d, fun c => s (e c)) c hc
  have h' : ((d, fun c => s (e c)) : ℤ × (G.Component → ℚ)) + (-1, 0) =
      (d + -1, fun c => s (e c)) := by
    refine Prod.ext ?_ ?_
    · simp
    · simp
  rwa [h'] at key

/-- **The hat half of the core lemma.**  A map `φ` of the monomial models with
`φ d = ε d' φ` for a unit `ε`, carrying the variable of the marked column `m i` to the variable of
`m' i`, preserving the labelled bidegrees and bijective on homology, induces isomorphisms of the
homologies with the marked variables set to zero, in every bidegree. -/
theorem nonempty_gridHomology_addEquiv_of_quasiIsoOn {G : Diagram n} {G' : Diagram n'}
    {m : Fin l → Fin n} {m' : Fin l → Fin n'} (hm : Function.Injective m)
    (hm' : Function.Injective m') (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB n' → ℤˣ}
    (hS : IsSignFunction k S) (hS' : IsSignFunction k S')
    (φ : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k]
      ((Equiv.Perm (Fin n') × (Fin n' → ℕ)) →₀ k)) {ε : k} (hε : IsUnit ε)
    (hφd : φ ∘ₗ G.blockedBoundary k S ∅ = ε • (G'.blockedBoundary k S' ∅ ∘ₗ φ))
    (hφU : ∀ i, φ ∘ₗ mulVar k (Equiv.Perm (Fin n)) (m i) =
      mulVar k (Equiv.Perm (Fin n')) (m' i) ∘ₗ φ)
    (hφdeg : ∀ (d : ℤ) (s : Fin l → ℚ), ∀ c ∈ G.gradedPiece k ∅ d (fun c => s (e c)),
      φ c ∈ G'.gradedPiece k ∅ d (fun c => s (e' c)))
    (hq : QuasiIsoOn (G.blockedBoundary k S ∅) (G'.blockedBoundary k S' ∅) φ ⊤ ⊤) (d : ℤ)
    (s : Fin l → ℚ) :
    Nonempty (G.gridHomology k S (Finset.univ.image m) d (fun c => s (e c)) ≃+
      G'.gridHomology k S' (Finset.univ.image m') d (fun c => s (e' c))) := by
  have hU : ∀ (Z : Finset (Fin n)) j, mulVar k (Equiv.Perm (Fin n)) j ∘ₗ G.blockedBoundary k S Z =
      G.blockedBoundary k S Z ∘ₗ mulVar k (Equiv.Perm (Fin n)) j := fun Z j => by
    rw [blockedBoundary_eq_signedCountOp]
    exact G.mulVar_comp_signedCountOp S Z 0 j
  have hK : ∀ (Z : Finset (Fin n)) j, killVar k (Equiv.Perm (Fin n)) j ∘ₗ G.blockedBoundary k S Z =
      G.blockedBoundary k S (insert j Z) ∘ₗ killVar k (Equiv.Perm (Fin n)) j := fun Z j => by
    rw [blockedBoundary_eq_signedCountOp, blockedBoundary_eq_signedCountOp]
    exact G.killVar_comp_signedCountOp S Z 0 j
  have hU' : ∀ (Z : Finset (Fin n')) j,
      mulVar k (Equiv.Perm (Fin n')) j ∘ₗ G'.blockedBoundary k S' Z =
        G'.blockedBoundary k S' Z ∘ₗ mulVar k (Equiv.Perm (Fin n')) j := fun Z j => by
    rw [blockedBoundary_eq_signedCountOp]
    exact G'.mulVar_comp_signedCountOp S' Z 0 j
  have hK' : ∀ (Z : Finset (Fin n')) j,
      killVar k (Equiv.Perm (Fin n')) j ∘ₗ G'.blockedBoundary k S' Z =
        G'.blockedBoundary k S' (insert j Z) ∘ₗ killVar k (Equiv.Perm (Fin n')) j := fun Z j => by
    rw [blockedBoundary_eq_signedCountOp, blockedBoundary_eq_signedCountOp]
    exact G'.killVar_comp_signedCountOp S' Z 0 j
  obtain ⟨hchain, hqZ⟩ := quasiIsoOn_killVars_comp (L := Fin l)
    (fun Z => G.blockedBoundary k S Z) (fun Z => ε • G'.blockedBoundary k S' Z)
    (fun Z => G.blockedBoundary_comp_blockedBoundary_of_isSignFunction k hS Z) hU hK
    (fun Z => by
      rw [LinearMap.smul_comp, LinearMap.comp_smul,
        G'.blockedBoundary_comp_blockedBoundary_of_isSignFunction k hS' Z, smul_zero, smul_zero])
    (fun Z j => by rw [LinearMap.comp_smul, LinearMap.smul_comp, hU'])
    (fun Z j => by rw [LinearMap.comp_smul, LinearMap.smul_comp, hK'])
    hm hm' φ (by rw [hφd, LinearMap.smul_comp]) hφU ((quasiIsoOn_smul_right_iff hε).2 hq)
    Finset.univ
  obtain ⟨E⟩ := nonempty_pieceHomology_linearEquiv_of_quasiIsoOn
    (G.blockedBoundary k S (Finset.univ.image m)) (G'.blockedBoundary k S' (Finset.univ.image m'))
    (killVars k (Equiv.Perm (Fin n')) (Finset.univ.image m') ∘ₗ φ) (G.labelledDegree e)
    (G'.labelledDegree e') (-1, 0) (Finset.univ.image m) (Finset.univ.image m')
    (fun g c hc => G.blockedBoundary_mem_piece_labelledDegree e S _ g c hc)
    (fun g c hc => G'.blockedBoundary_mem_piece_labelledDegree e' S' _ g c hc)
    (fun g c hc => by
      obtain ⟨d₀, s₀⟩ := g
      rw [piece_labelledDegree] at hc ⊢
      have hc0 : c ∈ G.gradedPiece k ∅ d₀ (fun c => s₀ (e c)) :=
        Finsupp.mem_supported _ _ |>.2 fun p hp =>
          ⟨fun i hi => absurd hi (Finset.notMem_empty i),
            ((Finsupp.mem_supported _ _).1 hc hp).2⟩
      exact killVars_mem_piece _ _ _ (hφdeg d₀ s₀ c hc0))
    hε (fun c hc => hchain c hc) ((quasiIsoOn_smul_right_iff hε).1 hqZ) (d, s)
  obtain ⟨E1⟩ := G.nonempty_gridHomology_equiv_pieceHomology k S (Finset.univ.image m) hS d
    (fun c => s (e c))
  obtain ⟨E2⟩ := G'.nonempty_gridHomology_equiv_pieceHomology k S' (Finset.univ.image m') hS' d
    (fun c => s (e' c))
  obtain ⟨B⟩ := G.nonempty_pieceHomology_labelledDegree e
    (G.blockedBoundary k S (Finset.univ.image m)) (Finset.univ.image m) d s
  obtain ⟨B'⟩ := G'.nonempty_pieceHomology_labelledDegree e'
    (G'.blockedBoundary k S' (Finset.univ.image m')) (Finset.univ.image m') d s
  exact ⟨(E1.trans (B.symm.trans (E.trans (B'.trans E2.symm)))).toAddEquiv⟩

/-- **The core lemma.**  Let `φ` be a linear map from the free module on the generators `U^m x`
of `G` to that of `G'` which commutes or anticommutes with the differentials of the associated
graded complexes, carries multiplication by the variable of the marked column `m i` to
multiplication by the variable of `m' i`, carries the generators of bidegree `(d, s ∘ e)` into
the span of the generators of bidegree `(d, s ∘ e')`, and is bijective on homology.  Then the
two marked diagrams have the same minus and hat homology. -/
theorem minusHatEquiv_of_quasiIso {G : Diagram n} {G' : Diagram n'} {m : Fin l → Fin n}
    {m' : Fin l → Fin n'} (hm : Function.Injective m) (hm' : Function.Injective m')
    (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB n' → ℤˣ}
    (hS : IsSignFunction k S) (hS' : IsSignFunction k S')
    (φ : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k]
      ((Equiv.Perm (Fin n') × (Fin n' → ℕ)) →₀ k))
    (hφd : φ ∘ₗ G.blockedBoundary k S ∅ = G'.blockedBoundary k S' ∅ ∘ₗ φ ∨
      φ ∘ₗ G.blockedBoundary k S ∅ = -(G'.blockedBoundary k S' ∅ ∘ₗ φ))
    (hφU : ∀ i, φ ∘ₗ mulVar k (Equiv.Perm (Fin n)) (m i) =
      mulVar k (Equiv.Perm (Fin n')) (m' i) ∘ₗ φ)
    (hφdeg : ∀ (d : ℤ) (s : Fin l → ℚ), ∀ c ∈ G.gradedPiece k ∅ d (fun c => s (e c)),
      φ c ∈ G'.gradedPiece k ∅ d (fun c => s (e' c)))
    (hinj : ∀ c, G.blockedBoundary k S ∅ c = 0 →
      φ c ∈ LinearMap.range (G'.blockedBoundary k S' ∅) →
        c ∈ LinearMap.range (G.blockedBoundary k S ∅))
    (hsurj : ∀ c', G'.blockedBoundary k S' ∅ c' = 0 →
      ∃ c, G.blockedBoundary k S ∅ c = 0 ∧
        c' - φ c ∈ LinearMap.range (G'.blockedBoundary k S' ∅)) :
    G.MinusHatEquiv k G' m m' e e' S S' := by
  refine ⟨exists_minusHomology_addEquiv_of_quasiIso e e' hS hS' φ hφd hφU hφdeg hinj hsurj,
    fun d s => ?_⟩
  have hq : QuasiIsoOn (G.blockedBoundary k S ∅) (G'.blockedBoundary k S' ∅) φ ⊤ ⊤ := by
    refine ⟨fun c _ hdc ⟨b', _, hb'⟩ => ?_, fun c' _ hdc' => ?_⟩
    · obtain ⟨b, hb⟩ := hinj c hdc ⟨b', hb'⟩
      exact ⟨b, Submodule.mem_top, hb⟩
    · obtain ⟨c, hdc, b', hb'⟩ := hsurj c' hdc'
      exact ⟨c, Submodule.mem_top, hdc, b', Submodule.mem_top, hb'⟩
  rcases hφd with h | h
  · exact nonempty_gridHomology_addEquiv_of_quasiIsoOn hm hm' e e' hS hS' φ (ε := 1) isUnit_one
      (by rw [h, one_smul]) hφU hφdeg hq d s
  · exact nonempty_gridHomology_addEquiv_of_quasiIsoOn hm hm' e e' hS hS' φ (ε := -1)
      isUnit_one.neg (by rw [h]; exact (neg_one_smul k (G'.blockedBoundary k S' ∅ ∘ₗ φ)).symm)
      hφU hφdeg hq d s

/-- The core lemma for a homotopy equivalence: a pair of maps `φ`, `ψ` as in
`Grid.Diagram.minusHatEquiv_of_quasiIso` (only `φ` needs the conditions on the variables and
the bidegrees) with `ψ ∘ φ` and `φ ∘ ψ` homotopic to plus or minus the identity. -/
theorem minusHatEquiv_of_homotopyEquiv {G : Diagram n} {G' : Diagram n'} {m : Fin l → Fin n}
    {m' : Fin l → Fin n'} (hm : Function.Injective m) (hm' : Function.Injective m')
    (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB n' → ℤˣ}
    (hS : IsSignFunction k S) (hS' : IsSignFunction k S')
    (φ : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k]
      ((Equiv.Perm (Fin n') × (Fin n' → ℕ)) →₀ k))
    (ψ : ((Equiv.Perm (Fin n') × (Fin n' → ℕ)) →₀ k) →ₗ[k]
      ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k))
    (H : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k]
      ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k))
    (H' : ((Equiv.Perm (Fin n') × (Fin n' → ℕ)) →₀ k) →ₗ[k]
      ((Equiv.Perm (Fin n') × (Fin n' → ℕ)) →₀ k))
    (ε : ℤˣ)
    (hφd : φ ∘ₗ G.blockedBoundary k S ∅ = ((ε : ℤ) : k) • (G'.blockedBoundary k S' ∅ ∘ₗ φ))
    (hψd : ψ ∘ₗ G'.blockedBoundary k S' ∅ = ((ε : ℤ) : k) • (G.blockedBoundary k S ∅ ∘ₗ ψ))
    (hφU : ∀ i, φ ∘ₗ mulVar k (Equiv.Perm (Fin n)) (m i) =
      mulVar k (Equiv.Perm (Fin n')) (m' i) ∘ₗ φ)
    (hφdeg : ∀ (d : ℤ) (s : Fin l → ℚ), ∀ c ∈ G.gradedPiece k ∅ d (fun c => s (e c)),
      φ c ∈ G'.gradedPiece k ∅ d (fun c => s (e' c)))
    (η η' : ℤˣ)
    (hH : G.blockedBoundary k S ∅ ∘ₗ H + H ∘ₗ G.blockedBoundary k S ∅ =
      ψ ∘ₗ φ - ((η : ℤ) : k) • LinearMap.id)
    (hH' : G'.blockedBoundary k S' ∅ ∘ₗ H' + H' ∘ₗ G'.blockedBoundary k S' ∅ =
      φ ∘ₗ ψ - ((η' : ℤ) : k) • LinearMap.id) :
    G.MinusHatEquiv k G' m m' e e' S S' := by
  have hunit : ∀ u : ℤˣ, IsUnit (((u : ℤ) : k)) := fun u => by
    simpa using u.isUnit.map (Int.castRingHom k)
  have hq : QuasiIsoOn (G.blockedBoundary k S ∅) (G'.blockedBoundary k S' ∅) φ ⊤ ⊤ := by
    refine QuasiIsoOn.of_homotopyEquiv (H := H) (H' := H') (ψ := ψ) (hunit ε) (hunit η)
      (hunit η') (fun _ _ => Submodule.mem_top) (fun _ _ => Submodule.mem_top)
      (fun _ _ => Submodule.mem_top) (fun c _ => ?_) (fun c _ => ?_) (fun c _ => ?_)
    · simpa using LinearMap.congr_fun hψd c
    · have h := LinearMap.congr_fun hH c
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.id_apply] at h
      rw [add_assoc, h]
      abel
    · have h := LinearMap.congr_fun hH' c
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.id_apply] at h
      rw [add_assoc, h]
      abel
  refine minusHatEquiv_of_quasiIso hm hm' e e' hS hS' φ ?_ hφU hφdeg (fun c hdc ⟨b', hb'⟩ => ?_)
    (fun c' hdc' => ?_)
  · rcases Int.units_eq_one_or ε with rfl | rfl
    · left
      rw [hφd]
      simp
    · right
      rw [hφd, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      exact neg_one_smul k (G'.blockedBoundary k S' ∅ ∘ₗ φ)
  · obtain ⟨b, -, hb⟩ := hq.1 c Submodule.mem_top hdc ⟨b', Submodule.mem_top, hb'⟩
    exact ⟨b, hb⟩
  · obtain ⟨c, -, hdc, b', -, hb'⟩ := hq.2 c' Submodule.mem_top hdc'
    exact ⟨c, hdc, b', hb'⟩

end Diagram

end Grid
