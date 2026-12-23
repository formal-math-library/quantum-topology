/-
The lattice at one coloured point is spanned by the vectors of a larger handlebody.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.BundleIdempotents
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.HoleMaps
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.LoopVectors
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.NestedSpan
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.OnePointBasis

/-!
# The lattice at one coloured point

A surface with one coloured point is cut out of a surface without points that has one handle more.
If a basis of the lattice of the latter consists of images of vectors at the point, of all even
colours, under the maps of the new loops, then these vectors span the lattices at the point.

## Main results

* `FurtherTheorems.GraphLikeBasis.span_toState_eq_connectedLattice`
-/

noncomputable section

open BordismB hiding cylinder
open CategoryTheory Function GilmerMasbaum Metric Module FurtherNotions.PointAction Polynomial Set
open TemperleyLiebB hiding TLCat
open Canon (PlanarMatching TLCat)
open Canon.BHMVPlanar (petalRow vColour)
open Canon.PlanarMatching (loopCount petalSize)
open Canon.Skein (IsPlanarTangle)
open Canon.Skein.LineKink (Space)
open Canon.TL (basis diagram petalBand)
open FurtherNotions.QuantumAction (cylinder)
open TemperleyLiebB.Diagram (toMatching)
open WRT (BandedPoints PointStateSpace cableRow integralRing)
open WRT.PointStateSpace (connectedLattice)
open scoped Manifold ContDiff

namespace FurtherTheorems.GraphLikeBasis

section Idempotents

variable {A : ℂˣ} {δ : ℂ} (hδ : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) {c e : ℕ}
  (hΔ : ∀ l : ℕ, l < c + c → (Polynomial.Chebyshev.S ℂ l).eval δ ≠ 0)
  {φ : Diagram (c + c) (c + c) ≃ Diagram (c + c) (c + c)}
  (hφ : ∀ D, jwCoeff A (c + c) (φ D) = jwCoeff A (c + c) D)

include hδ hφ in
/-- A morphism after the Jones-Wenzl idempotent, the diagrams of which are renamed. -/
theorem sum_jwCoeff_comp {X : TLCat δ} (g : TLCat.of δ (c + c) ⟶ X) :
    ∑ D₀, jwCoeff A (c + c) D₀ • (diagram δ (toMatching (φ D₀)) ≫ g) =
      (∑ D₀, (TL.basis ℂ δ (c + c)).repr (jonesWenzl ℂ δ (c + c)) D₀ •
        diagram δ (toMatching D₀)) ≫ g := by
  subst hδ
  rw [Preadditive.sum_comp]
  refine Eq.trans (Finset.sum_congr rfl fun D _ => ?_) (φ.sum_comp _)
  rw [Linear.smul_comp, ← hφ]
  rfl

include hδ hφ hΔ

/-- Nothing passes from the idempotent to fewer strands. -/
theorem sum_jwCoeff_comp_eq_zero (he : e < c) {X : TLCat δ} (f : TLCat.of δ (c + c) ⟶ X)
    (g : X ⟶ TLCat.of δ (e + e)) :
    (∑ D₀, jwCoeff A (c + c) D₀ • (diagram δ (toMatching (φ D₀)) ≫ f)) ≫ g = 0 := by
  rw [sum_jwCoeff_comp hδ hφ, Category.assoc, sum_jonesWenzl_comp_eq_zero hΔ (by omega)]

/-- Only straight strands pass from the idempotent to a loop without circles. -/
theorem sum_jwCoeff_comp_gatedMatching {D : Diagram c c} (hD : D ≠ Diagram.id c) {X : TLCat δ}
    (g : _ ⟶ X) : (∑ D₀, jwCoeff A (c + c) D₀ • (diagram δ (toMatching (φ D₀)) ≫
      diagram δ (gatedMatching c 0 (toMatching D)))) ≫ g = 0 := by
  rw [sum_jwCoeff_comp hδ hφ, sum_jonesWenzl_comp_gatedMatching hΔ fun h => hD
    (toMatching.injective (h.trans Diagram.toMatching_id.symm)), Limits.zero_comp]

/-- The straight strands between the idempotent and a loop without circles. -/
theorem repr_sum_jwCoeff_comp_gatedMatching_id (g : _ ⟶ TLCat.of δ (c + c)) :
    (basis δ _ _).repr ((∑ D₀, jwCoeff A (c + c) D₀ • (diagram δ (toMatching (φ D₀)) ≫
      diagram δ (gatedMatching c 0 (toMatching (Diagram.id c))))) ≫ g) (PlanarMatching.id _) =
        (basis δ _ _).repr (eqToHom (of_petalSize δ c) ≫ g) (PlanarMatching.id _) := by
  rw [sum_jwCoeff_comp hδ hφ, Diagram.toMatching_id, diagram_gatedMatching_id, Category.assoc,
    sum_jonesWenzl_comp hΔ, map_smul, Finsupp.smul_apply, repr_sum_jonesWenzl_id, smul_eq_mul,
    mul_one]

end Idempotents

variable {S T : ExtendedSurface} {P : BandedPoints S} {i : Fin P.count} {C : ExtendedBordismB T S}

/-- The vectors of upper lollipops with straight strands. -/
theorem upperState_eqToHom {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {δ : ℂ} {e : ℕ} {U : ∀ b, PlanarMatching (petalSize ![b]) (e + e) → ℕ →
      Set C.toBordismB.carrier}
    (hU : ∀ b R k, IsThrough (BandedPoints.empty T) (P.recolour (update P.colour i (e + e)))
      C.toBordismB (U b R k)) (q : ℂ[X]) :
    upperState hp hA hU e q (eqToHom (of_petalSize δ e).symm) = toState p A _ ∘ₗ
      ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k •
        throughMap hp hA (hU e ((PlanarMatching.id _).cast rfl (petalSize_single e).symm) k) := by
  have h : (basis δ _ _).repr (eqToHom (of_petalSize δ e).symm) =
      Finsupp.single ((PlanarMatching.id _).cast rfl (petalSize_single e).symm) 1 :=
    (congrArg _ (diagram_id_cast δ _).symm).trans ((basis δ _ _).repr_self _)
  rw [upperState, h]
  generalize (PlanarMatching.id (petalSize ![e])).cast rfl (petalSize_single e).symm = M
  rw [Finset.sum_eq_single_of_mem M (Finset.mem_univ M) fun R _ hR =>
    Finset.sum_eq_zero fun k _ => by rw [Finsupp.single_eq_of_ne hR, zero_mul, zero_smul]]
  simp

/-- **Loops round a hole span the lattices at a coloured point.**  Let the lattice of the surface
with the hole have a basis of images of vectors `x c σ`, at the point of colour `2 c`, under the
maps of the new loops.  Then these vectors span the lattice at the point of colour `2 e`. -/
theorem span_toState_eq_connectedLattice (hP : P.count = 1) {D : ExtendedBordismB S T}
    {l₁ : D.toBordismB.carrier → (cylinder S).toBordismB.carrier}
    {l₂ : C.toBordismB.carrier → (cylinder S).toBordismB.carrier}
    (hDC : D.IsGluing C (cylinder S) l₁ l₂)
    {Φ : Space → (cylinder S).toBordismB.carrier} {τ : ℝ → ℝ} {d : ℝ}
    (hΦ : IsDoorChart P i (range l₁) (range l₂) Φ τ d) (hd : d ≤ 1 / 20)
    (hτ : ∀ v ∈ Icc (-22 : ℝ) 22, τ (v - 7) = stripLevel v) {m : ℕ} [Fact (2 * m + 1).Prime]
    (hp : 3 ≤ 2 * m + 1) (hp₅ : 5 ≤ 2 * m + 1) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
    [ConnectedSpace S.surface.carrier] [ConnectedSpace T.surface.carrier]
    [ConnectedSpace D.toBordismB.carrier] [ConnectedSpace C.toBordismB.carrier]
    {disc : ℂ → S.surface.carrier} (hdisc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ disc)
    (hdisci : Injective disc)
    (hΦdisc : ∀ q, (cylinderDiffeomorph S.surface (Φ q)).2 ∈ disc '' ball 0 1)
    {φ : ∀ c : Fin m, Diagram (c + c) (c + c) ≃ Diagram (c + c) (c + c)}
    (hφ : ∀ (c : Fin m) D, jwCoeff A (c + c) (φ c D) = jwCoeff A (c + c) D)
    {T₁ : ∀ c : Fin m, Diagram (c + c) (c + c) → Diagram c c → ℕ → Set (ℝ × ℝ)}
    {W : ∀ c : Fin m, Diagram (c + c) (c + c) → Diagram c c → ℕ → Set D.toBordismB.carrier}
    (hW : ∀ (c : Fin m) D₀ D₁ n, IsLowerLollipop P i P.colour l₁ l₂ (c + n) (c + c) (T₁ c D₀ D₁ n)
      (W c D₀ D₁ n))
    (hT₁ : ∀ (c : Fin m) D₀ D₁ n, IsPlanarTangle (cableRow (3 / 2) (c + c)) (petalRow ![c + n])
      (-2) (-(4 / 5)) (T₁ c D₀ D₁ n)
      ((toMatching (φ c D₀)).comp (gatedMatching c n (toMatching D₁)))
      (loopCount (toMatching (φ c D₀)) (gatedMatching c n (toMatching D₁))))
    {J : Type*} (b : Basis J (integralRing (2 * m + 1) A)
      (connectedLattice (2 * m + 1) A (BandedPoints.empty T)))
    {I : Fin m → Type*} {f : ∀ c : Fin m, I c → Fin (m - c) → J}
    (hf : ∀ k, ∃ c σ j, f c σ j = k)
    {x : ∀ c : Fin m, I c → RawSpace (2 * m + 1) A (P.recolour (update P.colour i (c + c)))}
    (hb : ∀ c σ j, (b (f c σ j) : PointStateSpace (2 * m + 1) A (BandedPoints.empty T)) =
      toState (2 * m + 1) A _ (loopMap (jwCoeff A c) (fun D₁ n => ∑ D₀, jwCoeff A (c + c) D₀ •
        throughMap hp hA ((hW c D₀ D₁ n).isThrough hDC)) A c j (x c σ)))
    (e : Fin m) :
    Submodule.span (integralRing (2 * m + 1) A) (range fun σ => toState (2 * m + 1) A _ (x e σ)) =
      connectedLattice (2 * m + 1) A (P.recolour (update P.colour i (e + e))) := by
  have hprime : (2 * m + 1).Prime := Fact.out
  have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 := ⟨_, rfl⟩
  have hΔ : ∀ l : ℕ, l + 1 < 2 * m + 1 → (Polynomial.Chebyshev.S ℂ l).eval δ ≠ 0 := fun l hl =>
    (isUnit_chebyshevS hprime hodd hA hδ hl).ne_zero
  have hδ0 : δ ≠ 0 := by simpa using hΔ 1 (by omega)
  -- the upper lollipops
  obtain ⟨U, hU, hUΦ, hUL, hUW⟩ := exists_upperLollipops hP hDC hΦ hd hτ hp hA hδ hδ0 (e + e)
  have hdoor : ∀ {a c k : ℕ} {T₁ : Set (ℝ × ℝ)} {W : Set D.toBordismB.carrier}
      {M : PlanarMatching c (petalSize ![a])} (hW : IsLowerLollipop P i P.colour l₁ l₂ a c T₁ W),
      IsPlanarTangle (cableRow (3 / 2) c) (petalRow ![a]) (-2) (-(4 / 5)) T₁ M k →
      IsDoorMap (V := fun c => RawSpace (2 * m + 1) A (P.recolour (update P.colour i c)))
        (upperState hp hA hU) (stripState P i hp hA δ e) A a (δ ^ k • diagram δ M)
          (throughMap hp hA (hW.isThrough hDC)) :=
    fun hW hT => isDoorMap_throughMap hp hA _ fun hq c => hUW hW hT hq c
  have ht : ∀ (c : Fin m) D₁ n,
      IsDoorMap (V := fun c => RawSpace (2 * m + 1) A (P.recolour (update P.colour i c)))
        (upperState hp hA hU) (stripState P i hp hA δ e) A (c + n)
          (∑ D₀, jwCoeff A (c + c) D₀ • (diagram δ (toMatching (φ c D₀)) ≫
            diagram δ (gatedMatching c n (toMatching D₁))))
          (∑ D₀, jwCoeff A (c + c) D₀ • throughMap hp hA ((hW c D₀ D₁ n).isThrough hDC)) :=
    fun c D₁ n => IsDoorMap.sum (fun D₀ _ => by
      rw [Canon.TL.diagram_comp]
      exact hdoor (hW c D₀ D₁ n) (hT₁ c D₀ D₁ n)) _
  obtain ⟨T₀, hT₀⟩ := exists_lowerTangles
  have hsep : ∀ a (g : TLCat.of δ (e + e) ⟶ TLCat.of δ (petalSize ![a])), ∃ t,
      IsDoorMap (V := fun c => RawSpace (2 * m + 1) A (P.recolour (update P.colour i c)))
        (upperState hp hA hU) (stripState P i hp hA δ e) A a g t := fun a =>
    exists_isDoorMap fun M => by
      obtain ⟨h1, -, h3, h4⟩ := hT₀ a _ M
      obtain ⟨W, hW⟩ := exists_isLowerLollipop (c := P.colour) hP hDC hΦ hd hτ
        (fun z hz => (tangle_level_mem h1 hz).1) h4 h3
      exact ⟨_, by simpa using hdoor hW h1⟩
  -- the lattice of the surface with the hole
  have hinj := injective_toState_empty T (2 * m + 1) A
  choose v hv using fun k =>
    surjective_toState (b k : PointStateSpace (2 * m + 1) A (BandedPoints.empty T))
  have hL := congrArg (Submodule.map (Submodule.subtype _)) b.span_eq
  rw [Submodule.map_span, ← range_comp, Submodule.map_top, Submodule.range_subtype,
    show (connectedLattice (2 * m + 1) A (BandedPoints.empty T)).subtype ∘ b =
      toState (2 * m + 1) A _ ∘ v from funext fun k => (hv k).symm, range_comp] at hL
  have htop := span_connectedLattice_eq_top hprime hp₅ hA (BandedPoints.empty T) fun i => i.elim0
  rw [← hL, Submodule.span_span_of_tower, ← Submodule.map_span] at htop
  have hLv := Submodule.comap_map_eq_of_injective (f := (toState (2 * m + 1) A
    (BandedPoints.empty T)).restrictScalars (integralRing (2 * m + 1) A)) hinj
      (Submodule.span _ (range v))
  rw [Submodule.map_span, LinearMap.coe_restrictScalars, hL] at hLv
  refine span_range_eq_of_isDoorMap
    (V := fun c => RawSpace (2 * m + 1) A (P.recolour (update P.colour i c)))
    (N := upperState hp hA hU) (S := stripState P i hp hA δ e) (e := e) hA
    (WRT.coe_mem_integralRing (by omega) hA) hδ surjective_toState
    (fun c hc => LinearMap.ext fun g =>
      toState_comp_stripMap_of_lt i P.colour hp hA hδ hδ0 hodd hc g)
    (fun g => LinearMap.congr_fun (toState_comp_stripMap i P.colour hp hA hδ hδ0 hodd g)) hLv.symm
    ?_ f hf (x := x) (r := fun c => jwCoeff A c) (eps_jonesWenzl _ _) ht
    (fun c hc D n g => sum_jwCoeff_comp_eq_zero hδ (fun l hl => hΔ l (by omega)) (hφ c) hc _ g)
    (fun D hD g => sum_jwCoeff_comp_gatedMatching hδ (fun l hl => hΔ l (by omega)) (hφ e) hD g)
    (fun g => repr_sum_jwCoeff_comp_gatedMatching_id hδ (fun l hl => hΔ l (by omega)) (hφ e) g)
    (fun c σ j => hinj ((hv _).trans (hb c σ j))) hsep (fun q hq y hy => ?_)
    (span_nestedStates (P := P.recolour (update P.colour i (e + e))) hP hp hA)
    fun w hw => exists_upperState_eq hP hDC hΦ hd hτ hp hA hodd hδ hδ0 hdisc hdisci hΦdisc
      (by omega) hU hUΦ hdoor hw
  · rw [← Submodule.comap_map_eq_of_injective hinj (Submodule.span ℂ (range v)), htop,
      Submodule.comap_top]
  · rw [upperState_eqToHom]
    simpa [LinearMap.sum_apply] using hUL e _ hq y hy

end FurtherTheorems.GraphLikeBasis

end
