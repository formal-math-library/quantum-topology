/-
Triangles followed by strips count the triangles with the other path at the top vertex.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.Proofs.BoundedLevels
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Proofs.LevelCount
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.Joining
import Canon.Lemmas.FurtherTheory.TriangleLevels.Proofs.AntichainEnds
import Canon.Lemmas.FloerTheory.TriangleEdges.CornerCycle
import Canon.Lemmas.FurtherProofs.FloerNaturality.Composition.Proofs.FiniteTriangles

/-!
# Triangles followed by strips

A family over the triangle followed, after a long neck at its top vertex, by a family over the strip
has the end of the strip as path at this vertex.  Up to each bound on the multiplicity its rigid
triangles are the pairs of a triangle and a strip.  So coefficients that are the counts of regular
families up to each bound, convolved with the counts of a regular joining, are again of this kind.

## Main definitions

* `FurtherProofs.FloerNaturality.strips`: the numbers of strips of each multiplicity.
* `FurtherProofs.FloerNaturality.IsTriangleCount`: coefficients that are counts of triangles up
  to each multiplicity.

## Main results

* `FurtherProofs.FloerNaturality.IsTriangleCount.splice`: the convolution with the strips.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (triangles)
open FurtherTheory.TriangleLevels (HasTriangleAntichain)
open FloerAnalysis.FlavourLevels (convolve IsClassClosed RespectsBlock)
open scoped Manifold ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}

/-- The number modulo two of the solutions of index zero of each multiplicity at a basepoint, for
the paths `S t`. -/
abbrev strips (m : Fin D.k) (S : ℝ → D.PathOn) (v v' : D.Generator i l) : ℤ → ZMod 2 :=
  continuationCount (range ∘ D.curve i) (range ∘ D.curve l) (D.w m) (fun s t => S t s) v.1 v'.1

/-- Solutions join a generator in a set that is closed under classes of discs only with those in
the set. -/
theorem respectsBlock_strips (m : Fin D.k) (S : ℝ → D.PathOn) {G : Set (D.Generator i l)}
    (hG : ∀ {v v' : D.Generator i l}, D.DiscClass v v' → (v ∈ G ↔ v' ∈ G)) :
    RespectsBlock (strips m S) G G := fun v v' n hne => by
  obtain ⟨u, φ, -⟩ := nonempty_of_ncard_ne_zero fun h0 => hne (by
    show ((ncard _ : ℕ) : ZMod 2) = 0
    rw [h0, Nat.cast_zero])
  exact hG φ

/-- Up to each multiplicity the coefficients `c` are, between corners in the three sets, the numbers
of the rigid triangles of a regular family with the paths `J` at the vertices. -/
def IsTriangleCount (Δ : MultiAnalyticData D) (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : Fin D.k)
    (J : Fin N → Fin N → D.PathOn) (G₁ : Set (D.Generator i j)) (G₂ : Set (D.Generator j l))
    (G₃ : Set (D.Generator i l))
    (c : D.Generator i j → D.Generator j l → D.Generator i l → ℤ → ZMod 2) : Prop :=
  ∀ b : ℕ, ∃ K, Δ.IsRegularFamily p J i j l K ∧
    ∀ x ∈ G₁, ∀ y ∈ G₂, ∀ v ∈ G₃, ∀ n ≤ (b : ℤ), triangles m K x y v n = c x y v n

variable {Δ : MultiAnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : Fin D.k}
  {J J' : Fin N → Fin N → D.PathOn} {G₁ : Set (D.Generator i j)} {G₂ : Set (D.Generator j l)}
  {G₃ : Set (D.Generator i l)}
  {c : D.Generator i j → D.Generator j l → D.Generator i l → ℤ → ZMod 2}

/-- Discs of positive index are found for a path of the data whose discs of low index between the
generators of a closed set are regular. -/
theorem hasPositiveIndexOn_of_isLowRegular (hp : 2 < p) (hp' : p ≠ ⊤) {a b : Fin N} (hab : a ≠ b)
    {P : D.PathOn} {G : Set (D.Generator a b)} (hP : (Δ.pairData a b hab).IsPath P)
    (hG : IsClassClosed (D.pair a b hab) G) (hlow : IsLowRegular (D := D.pair a b hab) p G P) :
    HasPositiveIndexOn D P G where
  mem_iff φ := hG _ _ ⟨φ⟩
  one_le hx φ _ hw hne _ hμ := hlow.one_le (A := Δ.pairData a b hab) hp hp' hP hx
    ((hG _ _ ⟨φ⟩).1 hx) hμ hw hne

/-- Generic families over the triangle are regular ones. -/
theorem holdsForGenericTriangleFamily_isRegularFamily (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJij : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J i j))
    (hJjl : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J j l))
    (hJil : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J i l)) :
    HoldsForGenericTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) (Δ.IsRegularFamily p J i j l) := by
  intro T hT
  obtain ⟨hex, U, hU, hd, hUP⟩ := Δ.holdsForGenericTriangleFamily_hasRegularTriangles hij hjl hil
    hJij hJjl hJil hp hp' (fun T _ => Δ.hasTriangleCoefficients hij hjl _ _ _ T)
    (fun T _ => Δ.hasTriangleFredholm hij hjl hil hJij hJjl hJil hp hp' T) T hT
  exact ⟨hex, U, hU, hd, fun M hM => ⟨hUP M hM, T, hT, M.2⟩⟩

/-- Non-negative classes of index zero with bounded multiplicity at the basepoint have bounded
multiplicities at the marked points. -/
theorem exists_bound_of_hasTriangleAntichain (Δ : MultiAnalyticData D) (hk : D.k = 1) (m : Fin D.k)
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hanti : ∀ x ∈ G₁, ∀ y ∈ G₂, ∀ v ∈ G₃, HasTriangleAntichain ∅ x y v) (b : ℕ) :
    ∃ M : ℕ, ∀ x ∈ G₁, ∀ y ∈ G₂, ∀ v ∈ G₃, ∀ ψ : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      (∃ n ∈ Iic (b : ℤ), IsTriangleMultiplicity (D.w m) ψ n) →
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → 0 ≤ k) →
      ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ) := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  have hbound : ∀ (x : G₁) (y : G₂) (v : G₃) (n : Icc (0 : ℤ) b), ∃ M : ℕ,
      ∀ ψ : D.TriClass x.1 y.1 v.1,
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
        IsTriangleMultiplicity (D.w m) ψ n →
        (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → 0 ≤ k) →
        ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ) := fun x y v n => by
    obtain ⟨M, hM⟩ := FurtherTheory.TriangleLevels.exists_multiplicity_bound_of_antichain Δ hij hjl
      hil (hanti x x.2 y y.2 v v.2) 0 fun _ => (n : ℤ)
    exact ⟨M, fun ψ hψ hn h0 => hM ψ hψ (fun m' => Subsingleton.elim m m' ▸ hn) h0⟩
  choose B hB using hbound
  obtain ⟨M, hM⟩ := (finite_range fun q : G₁ × G₂ × G₃ × Icc (0 : ℤ) b =>
    B q.1 q.2.1 q.2.2.1 q.2.2.2).bddAbove
  exact ⟨M, fun x hx y hy v hv ψ hψ ⟨n, hn, hψn⟩ h0 z hz k hk =>
    (hB ⟨x, hx⟩ ⟨y, hy⟩ ⟨v, hv⟩ ⟨n, h0 _ (Δ.w_mem m) n hψn, hn⟩ ψ hψ hψn h0 z hz k hk).trans
      (Int.ofNat_le.2 (hM ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨v, hv⟩, ⟨n, h0 _ (Δ.w_mem m) n hψn, hn⟩⟩, rfl⟩))⟩

/-- **A regular family before a joining.**  A regular family over the triangle and a joining,
regular in low index, of its path at the top vertex are the inputs of a long neck, with a bound for
the classes of index zero with multiplicity at most `b` at the basepoint. -/
theorem exists_neckInputs (hk : D.k = 1) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hp : 2 < p)
    (hp' : p ≠ ⊤)
    (hJij : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J i j))
    (hJjl : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J j l))
    {F : D.FamilyOn} (hF : Δ.IsRegularFamily p J i j l F) {P : D.PathOn} {S : ℝ → D.PathOn} {T : ℝ}
    (hS : IsLowRegularJoining (Δ.pairData i l hil) p G₃ S (J i l) P T)
    (h₁ : HasPositiveIndexOn D (J i j) G₁) (h₂ : HasPositiveIndexOn D (J j l) G₂)
    (h₃ : IsClassClosed (D.pair i l hil) G₃)
    (hanti : ∀ x ∈ G₁, ∀ y ∈ G₂, ∀ v ∈ G₃, HasTriangleAntichain ∅ x y v) (m : Fin D.k) (b : ℕ) :
    ∃ (T₀ : ℝ) (M : ℕ), Δ.NeckInputs p (J i j) (J j l) (J i l) P F T₀ S T G₁ G₂ G₃ M ∧
      ∀ x ∈ G₁, ∀ y ∈ G₂, ∀ v ∈ G₃, ∀ ψ : D.TriClass x y v,
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
        (∃ n ≤ (b : ℤ), IsTriangleMultiplicity (D.w m) ψ n) →
        (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → 0 ≤ k) →
        ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ) := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have hbot := hasPositiveIndexOn_of_isLowRegular hp hp' hil hS.isPath_bot h₃ hS.bot
  obtain ⟨hreg, T₀, hT₀, hfam⟩ := hF
  obtain ⟨M, hM⟩ := exists_bound_of_hasTriangleAntichain Δ hk m hij hjl hil hanti b
  have htri : ∀ x ∈ G₁, ∀ y ∈ G₂, ∀ v ∈ G₃, ∀ ψ : D.TriClass x y v,
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F ψ, ∀ μ,
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
        0 ≤ μ ∧ (μ = 0 → IsRegularTriangle p F (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1 y.1 v.1 u) :=
    fun x _ y _ v _ ψ _ u hu μ hμ => ⟨Δ.index_nonneg_of_mem (J := ⟨F, hfam⟩) hij hjl hil hJij hJjl
      hS.isPath_bot (Δ.hasTriangleFredholmIndex hij hjl hil hJij hJjl hS.isPath_bot hp hp' T₀) hμ
        hreg hu, fun _ => hreg x.1 y.1 v.1 ψ u hu⟩
  exact ⟨T₀, M,
    { path_fst := hJij
      path_snd := hJjl
      family := hfam
      one_le := hT₀
      joining := hS.joins
      path_strip := hS.isPath
      fst := h₁
      snd := h₂
      bottom := hbot
      top := hasPositiveIndexOn_of_isLowRegular hp hp' hil hS.isPath_top h₃ hS.top
      strip := fun v hv v' hv' φ w hw μ hμ => ⟨hS.zero_le_index hp hp' hv hv' hμ hw,
        fun h0 => hS.isRegularMember hp hp' hv hv' hμ (h0.trans_le zero_le_one) hw⟩
      triangle := htri
      finite_strip := fun v hv v' _ => by
        obtain ⟨L, z, hz⟩ := (Δ.pairData i l hil).exists_range_eq_marked
        have hoff := (Δ.pairData i l hil).mem_offCurves_of_range_eq hz
        have hfin := hS.finite_points hp hp' hk (fun x hx y h => (h₃ x y h).1 hx) hz hv v'
        refine ((finite_Iic (Finsupp.equivFunOnFinite.symm fun _ : Fin L => M)).biUnion fun k _ =>
          have := hfin k
          finite_range fun t : {t : Degeneration.Point
            (Degeneration.familyPoints (D := D.pair i l hil) S) v v' //
              Degeneration.exponent (D.curve i) (D.curve l) z t.1.1 = k} => t.1.2.1).subset ?_
        rintro u ⟨φ, hφ, hφM, hu⟩
        refine mem_biUnion (x := Degeneration.exponent (D.curve i) (D.curve l) z φ) (fun a => ?_)
          ⟨⟨⟨⟨φ, hφ⟩, u, hu⟩, rfl⟩, rfl⟩
        obtain ⟨n, hn, -⟩ := Degeneration.existsUnique_mult φ (hoff a)
        rw [Degeneration.exponent_apply hoff hn]
        exact Int.toNat_le.2 (hφM _ (hz.subset (mem_range_self a)) n hn)
      finite_triangle := fun x hx y hy v hv => finite_rigidTriangles_of_le m hij hjl hil hp hp'
        (J₀ := ![J i j, J j l, J i l])
        (Fin.forall_fin_succ.2 ⟨hJij, Fin.forall_fin_two.2 ⟨hJjl, hS.isPath_bot⟩⟩) hfam h₁ h₂ hbot
        htri hx hy hv }, hM⟩

/-- **Triangles followed by strips.**  The counts of the triangles with the path `J i l` at the top
vertex, convolved with those of a joining of this path to `J' i l` that is regular in low index, are
counts of triangles with the path `J' i l`. -/
theorem IsTriangleCount.splice (h : IsTriangleCount Δ p m J G₁ G₂ G₃ c) (hk : D.k = 1)
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJij : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J i j))
    (hJjl : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J j l))
    (eij : J' i j = J i j) (ejl : J' j l = J j l) {S : ℝ → D.PathOn} {T : ℝ}
    (hS : IsLowRegularJoining (Δ.pairData i l hil) p G₃ S (J i l) (J' i l) T)
    (h₁ : HasPositiveIndexOn D (J i j) G₁) (h₂ : HasPositiveIndexOn D (J j l) G₂)
    (h₃ : IsClassClosed (D.pair i l hil) G₃)
    (hanti : ∀ x ∈ G₁, ∀ y ∈ G₂, ∀ v ∈ G₃, HasTriangleAntichain ∅ x y v) :
    IsTriangleCount Δ p m J' G₁ G₂ G₃ fun x y =>
      convolve (fun x v => c x y v) (strips m S) x := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  have hw : D.w m ∉ ⋃ c, familySet D.curve c := Δ.marked_finite_and_off.2 _ (Δ.w_mem m)
  have hbot := hasPositiveIndexOn_of_isLowRegular hp hp' hil hS.isPath_bot h₃ hS.bot
  intro b
  obtain ⟨F, hF, hFc⟩ := h b
  obtain ⟨T₀, M, H, hM⟩ := exists_neckInputs hk hij hjl hil hp hp' hJij hJjl hF hS h₁ h₂ h₃ hanti
    m b
  obtain ⟨K, hK, hn⟩ := H.exists_generic_triangleLevelCount_eq hij hjl hil hw m hp hp' hM (by
    rw [← eij, ← ejl]
    exact holdsForGenericTriangleFamily_isRegularFamily hij hjl hil hp hp' (eij ▸ hJij) (ejl ▸ hJjl)
      hS.isPath_top)
  refine ⟨K, hK, fun x hx y hy v hv n hnb => (hn ⟨x, hx⟩ ⟨y, hy⟩ ⟨v, hv⟩ n hnb).trans ?_⟩
  refine Eq.trans ?_ (FloerTheory.TriangleEdges.convolve_subtype (G := G₃)
    (a := fun x v => c x y v) (b := strips m S) x v (fun v' hv' => Or.inr fun k =>
      (respectsBlock_strips m S hbot.mem_iff).eq_zero_of_notMem k hv' hv) n).symm
  exact finsum_congr fun v' => Finset.sum_congr rfl fun k hk => congrArg (· * _)
    (hFc x hx y hy v' v'.2 k ((Finset.mem_Icc.1 hk).2.trans hnb))

end FurtherProofs.FloerNaturality
