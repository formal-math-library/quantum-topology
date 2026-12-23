/-
Lemmas only: one null homotopy for the counts of triangles of two families in all multiplicities.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.Proofs.BoundedLevels
import Canon.Lemmas.FurtherProofs.FloerNaturality.Proofs.PathLevels
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Homotopies between families over the triangle

Two regular families of structures over the triangle with the same paths at the vertices are joined
by a regular homotopy up to each bound on the multiplicity.  Modulo two the counts along these
homotopies have a limit, which is a null homotopy in all multiplicities at once (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, Proposition 8.13).

## Main definitions

* `FurtherTheory.FloerNaturality.IsNullHomotopy`: the equation in all multiplicities.

## Main results

* `FurtherTheory.FloerNaturality.exists_isNullHomotopy`: counts of regular families are homotopic.
-/

open Filter Set HeegaardFloer FloerAnalysis FurtherProofs.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (discs triangles)
open FurtherTheory.TriangleLevels (HasTriangleAntichain)
open FloerAnalysis.FlavourLevels (convolve HasDomainAntichain IsClassClosed)
open scoped ENNReal

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}

/-- The coefficients `h` are supported on non-negative classes of triangles of index minus one and
are, with the counts of discs, a null homotopy of the coefficients `c` between corners in the three
sets. -/
structure IsNullHomotopy (m : Fin D.k) (J : Fin N → Fin N → D.PathOn) (G₁ : Set (D.Generator i j))
    (G₂ : Set (D.Generator j l)) (G₃ : Set (D.Generator i l))
    (c h : D.Generator i j → D.Generator j l → D.Generator i l → ℤ → ZMod 2) : Prop where
  /-- A coefficient that is not zero has a class. -/
  exists_class : ∀ x y v n, h x y v n ≠ 0 → ∃ ψ : D.TriClass x y v,
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ (-1) ∧
      IsTriangleMultiplicity (D.w m) ψ n ∧
      ∀ q ∉ ⋃ a, familySet D.curve a, ∀ k, IsTriangleMultiplicity q ψ k → 0 ≤ k
  /-- The equation of a null homotopy. -/
  equation : ∀ x ∈ G₁, ∀ y ∈ G₂, ∀ v ∈ G₃, ∀ n,
    convolve (discs m (J i j)) (fun x' v => h x' y v) x v n +
      convolve (discs m (J j l)) (fun y' v => h x y' v) y v n +
      convolve (fun x v' => h x y v') (discs m (J i l)) x v n + c x y v n = 0

variable {Δ : MultiAnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  (hk : D.k = 1) (m : Fin D.k) {J : Fin N → Fin N → D.PathOn} (hij : i ≠ j) (hjl : j ≠ l)
  (hil : i ≠ l) (hJij : Δ.IsRegularPath p i j hij (J i j)) (hJjl : Δ.IsRegularPath p j l hjl (J j l))
  (hJil : Δ.IsRegularPath p i l hil (J i l)) {G₁ : Set (D.Generator i j)}
  {G₂ : Set (D.Generator j l)} {G₃ : Set (D.Generator i l)}
  (h₁ : HasDomainAntichain (D.pair i j hij) G₁) (h₁' : IsClassClosed (D.pair i j hij) G₁)
  (h₂ : HasDomainAntichain (D.pair j l hjl) G₂) (h₂' : IsClassClosed (D.pair j l hjl) G₂)
  (h₃ : HasDomainAntichain (D.pair i l hil) G₃) (h₃' : IsClassClosed (D.pair i l hil) G₃)
  (hanti : ∀ x ∈ G₁, ∀ y ∈ G₂, ∀ v ∈ G₃, HasTriangleAntichain ∅ x y v)

include hp hp' hk hij hjl hil hJij hJjl hJil h₁ h₁' h₂ h₂' h₃ h₃' hanti

/-- **Counts of regular families are homotopic.**  The counts of a regular family are homotopic to
coefficients that are, up to each multiplicity, those of another one with the same paths. -/
theorem exists_isNullHomotopy {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)
    {c : D.Generator i j → D.Generator j l → D.Generator i l → ℤ → ZMod 2}
    (hc : ∀ b : ℕ, ∃ K', Δ.IsRegularFamily p J i j l K' ∧
      ∀ x ∈ G₁, ∀ y ∈ G₂, ∀ v ∈ G₃, ∀ n ≤ (b : ℤ), triangles m K' x y v n = c x y v n) :
    ∃ h, IsNullHomotopy m J G₁ G₂ G₃ (fun x y v n => triangles m K x y v n + c x y v n) h := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have := (D.pair i j hij).finite_generator
  have := (D.pair j l hjl).finite_generator
  have := (D.pair i l hil).finite_generator
  obtain ⟨hreg, T₀, hT₀, hfam⟩ := hK
  choose K' hK' hcK using hc
  have hH : ∀ b : ℕ, ∃ (T : ℝ) (H : ℝ → EndomorphismFamily _ _), 1 ≤ T ∧
      IsRegularHomotopy Δ p i j l (J i j) (J j l) (J i l) b T K (K' b) H := fun b => by
    obtain ⟨hreg', T₁, hT₁, hfam'⟩ := hK' b
    exact exists_isRegularHomotopy Δ hij hjl hil hJij.path hJjl.path hJil.path hp hp'
      (fun T _ => Δ.hasTriangleFredholm hij hjl hil hJij.path hJjl.path hJil.path hp hp' T) hT₀
      hfam hfam' (isRegularUpTo_of_hasRegularTriangles b hreg)
      (isRegularUpTo_of_hasRegularTriangles b hreg')
  choose T H hT hH using hH
  let h : ℕ → D.Generator i j → D.Generator j l → D.Generator i l → ℤ → ZMod 2 := fun b x y v k =>
    (Nat.card (PathLevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m) (H b) x y v k) :
      ZMod 2)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hlim : ∀ x y v n, ∃ a, ∀ᶠ b in U, h b x y v n = a := fun x y v n => by
    obtain ⟨a, ha⟩ := Ultrafilter.eq_pure_of_finite (U.map fun b => h b x y v n)
    exact ⟨a, show {a} ∈ U.map fun b => h b x y v n by rw [ha]; exact rfl⟩
  choose L hL using hlim
  refine ⟨L, fun x y v n hne => ?_, fun x hx y hy v hv n => ?_⟩
  · obtain ⟨b, hb⟩ := (hL x y v n).exists
    rw [← hb] at hne
    obtain ⟨t⟩ := (Nat.card_pos_iff.1 (Nat.pos_of_ne_zero fun h0 => hne (by
      show ((Nat.card _ : ℕ) : ZMod 2) = 0
      rw [h0, Nat.cast_zero]))).1
    exact ⟨t.1.1.1, t.1.1.2, t.2, fun q hq k hk' =>
      (Δ.multiplicity_nonneg_of_triangle ((hH b).isTriangleFamily _) t.1.2.2 hq hk').1⟩
  · have hge : ∀ᶠ b : ℕ in U, n.toNat ≤ b := Filter.Eventually.filter_mono (Ultrafilter.of_le atTop)
      (eventually_ge_atTop _)
    have hall : ∀ᶠ b : ℕ in U, ∀ x y v, ∀ k ∈ Finset.Icc 0 n, h b x y v k = L x y v k :=
      eventually_all.2 fun x => eventually_all.2 fun y =>
        eventually_all.2 fun v => (Finset.Icc 0 n).eventually_all.2 fun k _ => hL x y v k
    obtain ⟨b, hb, he⟩ := (hge.and hall).exists
    have hn : n ≤ (b : ℤ) := (Int.self_le_toNat n).trans (by exact_mod_cast hb)
    have := convolve_pathLevelTriangle hij hjl hil hp hp' hJij hJjl hJil (hH b) hfam
      (hK' b).2.choose_spec.2 (isRegularUpTo_of_hasRegularTriangles b hreg)
      (isRegularUpTo_of_hasRegularTriangles b (hK' b).1) m hk h₁ h₁' h₂ h₂' h₃ h₃' hanti hx hy hv hn
    have hc : ∀ {k}, k ∈ Finset.Icc 0 n → n - k ∈ Finset.Icc 0 n := fun hk => by
      rw [Finset.mem_Icc] at hk ⊢
      omega
    refine Eq.trans ?_ this
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_)
      (congrArg _ (hcK b x hx y hy v hv n hn).symm) <;>
      refine finsum_congr fun q => Finset.sum_congr rfl fun k hk => ?_
    · exact congrArg _ (he q y v _ (hc hk)).symm
    · exact congrArg _ (he x q v _ (hc hk)).symm
    · exact congrArg (· * _) (he x y q _ hk).symm

end FurtherTheory.FloerNaturality
