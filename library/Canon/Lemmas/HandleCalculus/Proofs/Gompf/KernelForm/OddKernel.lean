/-
The form of the curves of the sheets of a map with a deck transformation.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.HermitianKernel
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.SheetClasses
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.SheetEnds
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.OddForm.Extension

/-!
# The form of the curves of sheets that a deck transformation exchanges

Let a map be one to one off some sheets with handles, and let a deck transformation exchange half of
the sheets with the others.  The classes of the curves in half of the sheets and their images span
the kernel of the map modulo two, and the hermitian form on the kernel has the values of a handle
form on them.

## Main definitions

* `HandleCalculus.Gompf.IsDeck`: a deck transformation of a map over an open set with a system.
* `HandleCalculus.Gompf.sheetCurve`: the curves in half of the sheets.

## Main results

* `HandleCalculus.Gompf.top_le_span_kernelMapRing_of_deck`: the classes and their images span.
* `HandleCalculus.Gompf.exists_handleForm`: the handle form.
-/

open Canon Canon.EdgeTwist Function Submodule Set Filter Topology Finsupp
open HandleCalculus.Wall (ClosedFour thinCircle)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

section Deck

variable {M : ClosedFour} {Y S : Type} [TopologicalSpace Y] [CommRing S] {f : C(M.carrier, Y)}
  {W : Set Y} {θ : EdgeTwist W S} {τ σ : S →+* S}

/-- A **deck transformation** of a map `f` over an open set `W` with a system of rank one: an
involution `d` of the part over `W`, given by a positive local diffeomorphism `g`, over a map `D` of
the system.  The square of `D` is the multiplication by `c`, and `D` keeps hermitian products. -/
structure IsDeck (D : SystemMap θ θ σ) (τ : S →+* S) (c : S) (d : C(f ⁻¹' W, f ⁻¹' W))
    (g : M.carrier → M.carrier) : Prop where
  unit_mul_unit_map : ∀ x, σ (D.unit x) * D.unit (D.map x) = c
  conj_unit_mul_unit : ∀ x, τ (D.unit x) * D.unit x = 1
  involutive : ∀ u, d (d u) = u
  comp_eq : D.map.comp (f.restrictPreimage W) = (f.restrictPreimage W).comp d
  coe_apply : ∀ u, (d u : M.carrier) = g u
  isLocalDiffeomorphAt : ∀ u ∈ f ⁻¹' W, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ g u
  preservesAt : ∀ u ∈ f ⁻¹' W, M.orientation.PreservesAt M.orientation g u

/-- The value of the hermitian form on the class of a turned curve is a value of the pairing with
the conjugate class. -/
theorem of_kernelForm {hW : IsOpen W} (hθ : θ.mapRing τ = θ.inv)
    {z w : LinearMap.ker (pushHomology θ (f.restrictPreimage W) 2)}
    {K : C(unitInterval × Circle, f ⁻¹' W)} {m : S} {y : TwistedChains (f ⁻¹' W) S 2}
    (hw : IsDouble (θ.comap (f.restrictPreimage W)) K m y w.1) {P : S → Prop}
    (h : ∀ x, IsDouble (θ.inv.comap (f.restrictPreimage W)) K (τ m) (mapCoeffs τ 2 y) x →
      P (twistedForm (hW.preimage f.continuous) rfl z.1 x)) : P (kernelForm f hW hθ z w) := by
  have key : ∀ (η : EdgeTwist W S) (_ : η = θ.inv) (h' : η.comap (f.restrictPreimage W) =
      (θ.comap (f.restrictPreimage W)).inv) x,
      IsDouble (η.comap (f.restrictPreimage W)) K (τ m) (mapCoeffs τ 2 y) x →
        P (twistedForm (hW.preimage f.continuous) h' z.1 x) := by
    rintro _ rfl _ x hx
    exact h x hx
  exact key _ hθ (comap_mapRing hθ (f.restrictPreimage W)) _ (hw.mapRing τ)

end Deck

section Extension

variable {S A R : Type} [CommRing S] [CommRing A] [CommRing R] {M N : ClosedFour}
  {f : C(M.carrier, N.carrier)} {h : M.carrier ≃ₜ N.carrier} {W : Set N.carrier} {ι κ : Type}
  {n : ι → ℕ} {φ : ι → CellModel 2 2 → N.carrier} {e : ∀ s, Fin (n s) → HandleModel → M.carrier}

/-- **The kernel over a ring of fractions.**  The form on the kernel of a map that is one to one off
some sheets with handles extends to a perfect form over a principal ideal domain with the same
fractions.  Elements that span the kernel modulo two generate it there up to multiples. -/
theorem exists_extension_of_isHandleSheet [IsDomain S] [IsNoetherianRing S] [CharZero S]
    (hh : f.Homotopic (h : C(M.carrier, N.carrier))) (hW : IsOpen W)
    (hs : ∀ s, IsHandleSheet f W (φ s) (e s))
    (hf : ∀ q ∉ W, (∃ s, q ∈ range (φ s)) ∨ ∀ᶠ q' in 𝓝 q, ∃! x, f x = q') {c : S}
    {τ σ : S ≃+* S} (hσσ : ∀ a, σ (σ a) = a) (hτσ : ∀ a, τ (σ a) = σ (τ a)) {θ : EdgeTwist W S}
    (hθ : θ.mapRing (τ : S →+* S) = θ.inv)
    (hθs : ∀ s (γ : SingularSimplex W 1), (∀ t, (γ t : N.carrier) =
      complexTube (φ s) (0, Circle.exp (2 * Real.pi * t 1))) → θ.val γ = -1)
    {D : SystemMap θ θ (σ : S →+* S)} {d : C(f ⁻¹' W, f ⁻¹' W)} {g : M.carrier → M.carrier}
    (hD : IsDeck D (τ : S →+* S) c d g) {ψ : S →+* A} (hψ : Surjective ψ)
    (hψ2 : RingHom.ker ψ = Ideal.span {2}) (hS2 : ¬IsUnit (2 : S))
    {x : κ → LinearMap.ker (pushHomology θ (f.restrictPreimage W) 2)}
    (hx : ⊤ ≤ span A (range (kernelMapRing θ (f.restrictPreimage W) ψ 2 ∘ x))) [IsDomain R]
    [IsPrincipalIdealRing R] {μ : S →+* R} {τ' σ' : R ≃+* R} (hR2 : IsUnit (2 : R))
    (hμ : Injective μ) (hμR : ∀ r, ∃ a s, s ≠ 0 ∧ μ s * r = μ a) (hτ' : ∀ a, τ' (μ a) = μ (τ a))
    (hσ' : ∀ a, σ' (μ a) = μ (σ a)) :
    ∃ (K : Type) (_ : AddCommGroup K) (_ : Module R K) (_ : Module.Finite R K)
      (H : K →ₗ[R] K →ₛₗ[(τ' : R →+* R)] R) (Y : K →ₛₗ[(σ' : R →+* R)] K)
      (ν : LinearMap.ker (pushHomology θ (f.restrictPreimage W) 2) → K),
      (∀ F : K →ₗ[R] R, ∃ z, ∀ w, H w z = F w) ∧ (∀ z : K, Y (Y z) = μ c • z) ∧
      (∀ z w : K, H (Y z) (Y w) = σ' (H z w)) ∧
      (∀ z w, H (ν z) (ν w) = μ (kernelForm f hW hθ z w)) ∧
      (∀ z, Y (ν z) = ν (D.kernelMap hD.comp_eq 2 z)) ∧
      ∀ z : K, ∃ r : R, r ≠ 0 ∧ r • z ∈ span R (range (ν ∘ x)) := by
  have := finite_ker_pushHomology_of_isHandleSheet hW hs hf θ 2
  have := finite_ker_pushHomology_of_isHandleSheet hW hs hf (θ.mapRing μ) 2
  have hu : ∀ s (γ : SingularSimplex W 1), (∀ t, (γ t : N.carrier) =
      complexTube (φ s) (0, Circle.exp (2 * Real.pi * t 1))) →
        IsUnit ((θ.mapRing μ).val γ - 1 : R) := fun s γ hγ => by
    rw [show (θ.mapRing μ).val γ = Units.map (μ : S →* R) (θ.val γ) from rfl, hθs s γ hγ]
    convert hR2.neg using 1
    norm_num
  have hends := fun α (hα : ((θ.mapRing μ).comap (f.restrictPreimage W)).coboundary 2 α = 0) =>
    exists_sub_coboundary_mem_of_isHandleSheet (k := 1) (θ := θ.mapRing μ) hW hs hf hu hα
  obtain ⟨H, hH⟩ := exists_kernelForm hh hW hμ hμR hσσ hτσ hτ' hσ' hθ hends D hD.unit_mul_unit_map
    hD.conj_unit_mul_unit hD.involutive hD.comp_eq hD.coe_apply hD.isLocalDiffeomorphAt
    hD.preservesAt
  obtain ⟨Y, hY⟩ := hH
  exact ⟨_, _, _, ‹_›, H, Y, kernelMapRing θ (f.restrictPreimage W) μ 2, hY.1, hY.2.1, hY.2.2.1,
    hY.2.2.2.1, hY.2.2.2.2, exists_smul_mem_span_kernelMapRing θ (f.restrictPreimage W) hψ hψ2
      two_ne_zero hS2 hμ hμR
      (exists_rightInverse_of_homotopic hh hW θ (k := 2) (by norm_num)).choose_spec hx⟩

end Extension

section Sheets

variable {S R : Type} [CommRing S] [CommRing R] {M N : ClosedFour} {f : C(M.carrier, N.carrier)}
  {h : M.carrier ≃ₜ N.carrier} {W Q : Set N.carrier} {ι : Type} {n : ι → ℕ}
  {φ : ι × Bool → CellModel 2 2 → N.carrier}
  {e : (Σ s : ι × Bool, Fin (n s.1)) → HandleModel → M.carrier}

/-- The curves of the handles in half of the sheets, one sheet `(s, b)` for each `s`. -/
def sheetCurve (b : Bool) : (Σ s, Fin (n s)) ⊕ (Σ s, Fin (n s)) →
    (Σ s : ι × Bool, Fin (n s.1)) ⊕ (Σ s : ι × Bool, Fin (n s.1)) :=
  Sum.map (fun i => ⟨(i.1, b), i.2⟩) fun i => ⟨(i.1, b), i.2⟩

/-- Curves of the same handle lie in the same sheet. -/
theorem eq_of_elim_sheetCurve_eq {b b' : Bool} {i j : (Σ s, Fin (n s)) ⊕ (Σ s, Fin (n s))}
    (h : (sheetCurve b i).elim id id = (sheetCurve b' j).elim id id) :
    b = b' ∧ i.elim id id = j.elim id id := by
  rcases i with ⟨s, i⟩ | ⟨s, i⟩ <;> rcases j with ⟨t, j⟩ | ⟨t, j⟩ <;> cases h <;> exact ⟨rfl, rfl⟩

/-- **The classes of the curves in half of the sheets** and their images under the deck
transformation span the kernel modulo two. -/
theorem top_le_span_kernelMapRing_of_deck (hs : ∀ s, IsHandleSheet f W (φ s) fun i => e ⟨s, i⟩)
    (hd : Pairwise fun s t => Disjoint (range (φ s)) (range (φ t))) (hφQ : ∀ s p, φ s p ∈ Q)
    (hf : ∀ q ∉ W, (∃ s, q ∈ range (φ s)) ∨ ∀ᶠ q' in 𝓝 q, ∃! x, f x = q') (hW : IsOpen W)
    (hQ : IsOpen Q) (hWQ : W ⊆ Q) {θ : EdgeTwist W S} {ψ : S →+* R} {η : EdgeTwist Q R}
    (hη : θ.mapRing ψ = η.comap ⟨inclusion hWQ, continuous_inclusion hWQ⟩)
    (hb : ∀ k, Bijective (pushHomology η (f.restrictPreimage Q) k)) (hψ : ψ 2 = 0) {σ : S →+* S}
    (hσ : ∀ a, ψ (σ a) = ψ a) {D : SystemMap θ θ σ} {d : C(f ⁻¹' W, f ⁻¹' W)}
    (hD : D.map.comp (f.restrictPreimage W) = (f.restrictPreimage W).comp d) {ε : S →+* ZMod 2}
    {r : ℝ}
    (hr : ∀ c, IsCurveTube f (complexTube (φ (c.elim id id).1)) (thinCircle r (curveTube e c)))
    (A : CurveClasses f hW θ ψ ε e r)
    (hA : ∀ i q, d (A.turn (sheetCurve false i) q) = A.turn (sheetCurve true i) q) :
    ⊤ ≤ span R (range (kernelMapRing θ (f.restrictPreimage W) ψ 2 ∘
      Sum.elim (A.cls ∘ sheetCurve false) (D.kernelMap hD 2 ∘ A.cls ∘ sheetCurve false))) := by
  let x := Sum.elim (A.cls ∘ sheetCurve false) (D.kernelMap hD 2 ∘ A.cls ∘ sheetCurve false)
  have h1 : ∀ (b : Bool) (i : (Σ s, Fin (n s)) ⊕ (Σ s, Fin (n s))), ∃ z,
      IsTurnClass ψ (θ.comap (f.restrictPreimage W))
        (thinCircle r (curveTube e (sheetCurve b i))) z.1 ∧
      kernelMapRing θ (f.restrictPreimage W) ψ 2 z ∈
        span R (range (kernelMapRing θ (f.restrictPreimage W) ψ 2 ∘ x)) := by
    rintro (_ | _) i
    · exact ⟨_, ⟨_, _, _, A.coe_turn _, A.map_factor, A.isDouble _⟩, subset_span ⟨.inl i, rfl⟩⟩
    · let a := (D.comap hD).unit (A.turn (sheetCurve false i) (0, 1))
      refine ⟨((a⁻¹ : Sˣ) : S) • D.kernelMap hD 2 (A.cls _), ⟨_, _, _, fun q => ?_, ?_,
        ((A.isDouble (sheetCurve false i)).map (D.comap hD)).smul _⟩, ?_⟩
      · exact (congrArg Subtype.val (hA i q)).trans (A.coe_turn _ q)
      · rw [mul_comm, mul_assoc, Units.mul_inv, mul_one]
        exact (hσ _).trans A.map_factor
      · rw [LinearMap.map_smulₛₗ]
        exact smul_mem _ _ (subset_span ⟨.inr i, rfl⟩)
  have h2 : ∀ c : (Σ s : ι × Bool, Fin (n s.1)) ⊕ (Σ s : ι × Bool, Fin (n s.1)), ∃ z,
      IsTurnClass ψ (θ.comap (f.restrictPreimage W)) (thinCircle r (curveTube e c)) z.1 ∧
      kernelMapRing θ (f.restrictPreimage W) ψ 2 z ∈
        span R (range (kernelMapRing θ (f.restrictPreimage W) ψ 2 ∘ x)) := by
    rintro (⟨⟨s, b⟩, i⟩ | ⟨⟨s, b⟩, i⟩)
    exacts [h1 b (.inl ⟨s, i⟩), h1 b (.inr ⟨s, i⟩)]
  choose z hz hz' using h2
  exact (top_le_span_kernelMapRing_of_isHandleSheet hs hd hφQ hf hW hQ hWQ hη hb hψ hr hz).trans
    (span_le.2 (range_subset_iff.2 hz'))

/-- **The handle form of the curves in half of the sheets.** -/
theorem exists_handleForm [IsDomain S] [IsNoetherianRing S] [CharZero S]
    (hh : f.Homotopic (h : C(M.carrier, N.carrier))) (hW : IsOpen W)
    (hs : ∀ s, IsHandleSheet f W (φ s) fun i => e ⟨s, i⟩)
    (hf : ∀ q ∉ W, (∃ s, q ∈ range (φ s)) ∨ ∀ᶠ q' in 𝓝 q, ∃! x, f x = q') {c : S}
    {τ σ : S ≃+* S} (hττ : ∀ a, τ (τ a) = a) (hσσ : ∀ a, σ (σ a) = a)
    (hτσ : ∀ a, τ (σ a) = σ (τ a)) (hcτ : τ c * c = 1) {θ : EdgeTwist W S}
    (hθ : θ.mapRing (τ : S →+* S) = θ.inv)
    (hθs : ∀ s (γ : SingularSimplex W 1), (∀ t, (γ t : N.carrier) =
      complexTube (φ s) (0, Circle.exp (2 * Real.pi * t 1))) → θ.val γ = -1)
    {D : SystemMap θ θ (σ : S →+* S)} {d : C(f ⁻¹' W, f ⁻¹' W)} {g : M.carrier → M.carrier}
    (hD : IsDeck D (τ : S →+* S) c d g) {ψ : S →+* R} (hψ : Surjective ψ)
    (hψ2 : RingHom.ker ψ = Ideal.span {2}) (hS2 : ¬IsUnit (2 : S)) {ε : S →+* ZMod 2}
    (hε : ∀ a, ε (τ a) = ε a) {r : ℝ} (A : CurveClasses f hW θ ψ ε e r)
    (hA : ∀ i q, d (A.turn (sheetCurve false i) q) = A.turn (sheetCurve true i) q)
    (hx : ⊤ ≤ span R (range (kernelMapRing θ (f.restrictPreimage W) ψ 2 ∘ Sum.elim
      (A.cls ∘ sheetCurve false) (D.kernelMap hD.comp_eq 2 ∘ A.cls ∘ sheetCurve false)))) :
    ∃ F : HandleForm c τ σ (Σ s, Fin (n s))
        (LinearMap.ker (pushHomology θ (f.restrictPreimage W) 2)),
      ∀ i, ε (F.quarter i) = tubeParity (curveTube e (sheetCurve false i)) := by
  have hm : ψ (τ A.factor) = 1 := by
    have h1 : ∀ a, ψ a = 0 ↔ 2 ∣ a := fun a => by
      rw [← RingHom.mem_ker, hψ2, Ideal.mem_span_singleton]
    obtain ⟨b, hb⟩ := (h1 (A.factor - 1)).1 (by rw [map_sub, A.map_factor, map_one, sub_self])
    rw [← sub_eq_zero, ← map_one ψ, ← map_sub, h1]
    exact ⟨τ b, by rw [← map_one τ, ← map_sub, hb, map_mul, map_ofNat]⟩
  choose q hq hqε using fun i => of_kernelForm hθ (A.isDouble i)
    (P := fun a => ∃ n, a = 4 * n ∧ ε n = tubeParity (curveTube e i)) fun x hx =>
      A.exists_self_eq i _ _ x hm hx (Finsupp.ext fun _ => hε _)
  refine ⟨⟨kernelForm f hW hθ, D.kernelMap hD.comp_eq 2, A.cls ∘ sheetCurve false,
    q ∘ sheetCurve false, kernelForm_symm hW hθ hττ, kernelForm_kernelMap_swap hW hθ hττ hσσ hτσ D
      hD.conj_unit_mul_unit hD.unit_mul_unit_map hcτ hD.involutive hD.comp_eq hD.coe_apply
      hD.isLocalDiffeomorphAt hD.preservesAt,
    fun i => hq _, fun i j hij => ?_, fun i => ?_, fun i j => ?_, fun _ _ _ hR2 hμ hμR hτ' hσ' =>
      exists_extension_of_isHandleSheet hh hW hs hf hσσ hτσ hθ hθs hD hψ hψ2 hS2 hx hR2 hμ hμR hτ'
        hσ'⟩, fun i => hqε _⟩
  · exact of_kernelForm hθ (A.isDouble _) (P := fun a => 4 ∣ a) fun x hx =>
      A.exists_eq_four_mul _ _ _ _ x (fun h => hij (eq_of_elim_sheetCurve_eq h).2) hx
  · refine of_kernelForm hθ (A.isDouble _) (P := fun a => ∃ n b, a = 2 * n ∧ 2 ∣ n * b - 1)
      fun x hx => ?_
    obtain ⟨n, hn, u, hu⟩ := A.exists_eq_two_mul _ _ _ x hm hx
    obtain ⟨b, hb⟩ := hψ (u⁻¹ : Rˣ)
    refine ⟨n, b, hn, ?_⟩
    rw [← Ideal.mem_span_singleton, ← hψ2, RingHom.mem_ker, map_sub, map_mul, ← hu, hb,
      Units.mul_inv, map_one, sub_self]
  · have h1 := (A.isDouble (sheetCurve false j)).map (D.comap hD.comp_eq)
    rw [show (D.comap hD.comp_eq).map.comp (A.turn (sheetCurve false j)) =
      A.turn (sheetCurve true j) from ContinuousMap.ext (hA j)] at h1
    exact of_kernelForm hθ h1 (P := fun a => 4 ∣ a) fun x hx => A.exists_eq_four_mul _ _ _ _ x
      (fun h => Bool.false_ne_true (eq_of_elim_sheetCurve_eq h).1) hx

end Sheets

end HandleCalculus.Gompf
