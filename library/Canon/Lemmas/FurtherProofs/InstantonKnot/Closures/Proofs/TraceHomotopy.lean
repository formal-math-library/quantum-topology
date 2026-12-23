/-
The traces of the capped Seifert surfaces of two matched closures.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.Matching
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.SuturePaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.TraceCurve

/-!
# The traces of two capped Seifert surfaces

Two closures of a knot whose pieces are matched differ by a homeomorphism of the surface of the
closure. It carries the curve in which the capped Seifert surface meets the surface to itself, up to
a homotopy.

## Main results

* `InstantonKnot.IsMatching.exists_homotopy`: the two curves, seen from one side.
* `InstantonKnot.IsMatching.exists_trace`: the image of the curve under the gluing map.
-/

open Set Topology Function Sutured
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A continuous logarithm of `1` on a connected space that vanishes somewhere is `0`. -/
theorem eq_zero_of_exp_eq_one {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {ν : X → ℝ}
    (hν : Continuous ν) (h : ∀ x, Complex.exp (ν x * .I) = 1) {x₀ : X} (h0 : ν x₀ = 0) (x : X) :
    ν x = 0 := by
  refine congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq (g₂ := fun _ => (0 : ℝ)) hν
    continuous_const (funext fun y => Circle.ext ?_) x₀ h0) x
  simp [h]

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] [T2Space Z] {oZ : Manifold.Orientation (𝓡 3) Z}
  {K : Knot.Link (𝓡 3) Z 1} [Fact (∃ F, Knot.IsSeifertSurface K F)]

/-- A path at the top or at the bottom of the exterior is homotopic to a path in the capped surface
with the same ends, if it turns equally often round the knot, and the logarithm of the dual map goes
along. -/
theorem exists_homotopy_log (G : KnotClosure K oZ) {f : G.M → ℝ} {g : ℝ → ℝ}
    (hh : IsHeight G.sutures f g) {c : ℝ} (hc : c = 1 ∨ c = -1) {p q : C(unitInterval, G.M)}
    (hp : ∀ s, f (p s) = c) (hq : ∀ s, f (q s) = c) (h0 : p 0 = q 0) (h1 : p 1 = q 1)
    {A : C(unitInterval, ℝ)}
    (hA : ∀ s, G.cappedDual (G.closure.inclM (p s)) = Complex.exp (A s * .I))
    (hB : ∀ s, G.cappedDual (G.closure.inclM (q s)) = 1) (hA0 : A 0 = 0) (hA1 : A 1 = 0) :
    ∃ (P : C(unitInterval × unitInterval, G.M)) (B : C(unitInterval × unitInterval, ℝ)),
      (∀ s, P (0, s) = p s ∧ B (0, s) = A s) ∧ (∀ s, P (1, s) = q s ∧ B (1, s) = 0) ∧
        (∀ t, P (t, 0) = p 0 ∧ B (t, 0) = 0) ∧ (∀ t, P (t, 1) = p 1 ∧ B (t, 1) = 0) ∧
          ∀ x, f (P x) = c ∧ G.cappedDual (G.closure.inclM (P x)) = Complex.exp (B x * .I) := by
  obtain ⟨P, hP0, hP1, hPl, hPr, hP⟩ : ∃ P : C(unitInterval × unitInterval, G.M),
      (∀ s, P (0, s) = p s) ∧ (∀ s, P (1, s) = q s) ∧ (∀ t, P (t, 0) = p 0) ∧
        (∀ t, P (t, 1) = p 1) ∧ ∀ x, f (P x) = c := by
    rcases hc with rfl | rfl
    · simp only [hh.eq_one_iff] at hp hq ⊢
      exact exists_homotopy_rPlus G hp hq h0 h1 (B := 0) hA (by simpa using hB) hA0 hA1
    · simp only [hh.eq_neg_one_iff] at hp hq ⊢
      exact exists_homotopy_rMinus G hp hq h0 h1 (B := 0) hA (by simpa using hB) hA0 hA1
  obtain ⟨-, -, -, -, -, ⟨hθ, hn, -⟩, -⟩ := G.isSeifertCapping
  let F : C(unitInterval × unitInterval, Circle) := ⟨fun x => ⟨G.cappedDual (G.closure.inclM (P x)),
    mem_sphere_zero_iff_norm.2 (hn _)⟩, (hθ.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hF (s : unitInterval) : F (0, s) = Circle.exp (A s) :=
    Circle.ext ((congrArg (fun x => G.cappedDual (G.closure.inclM x)) (hP0 s)).trans
      ((hA s).trans (Circle.coe_exp _).symm))
  let B := Circle.isCoveringMap_exp.liftHomotopy F A hF
  have hB0 (s : unitInterval) : B (0, s) = A s :=
    Circle.isCoveringMap_exp.liftHomotopy_zero F A hF s
  have hBP (x : unitInterval × unitInterval) :
      G.cappedDual (G.closure.inclM (P x)) = Complex.exp (B x * .I) := by
    rw [← Circle.coe_exp]
    exact congrArg Subtype.val
      (congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts F A hF) x).symm
  have hend (s : unitInterval) (h2 : ∀ t, P (t, s) = p s) (h3 : A s = 0) (t : unitInterval) :
      B (t, s) = 0 :=
    eq_zero_of_exp_eq_one (ν := fun t => B (t, s)) (by fun_prop)
      (fun t => by rw [← hBP, h2, hA, h3]; simp) ((hB0 s).trans h3) t
  refine ⟨P, B, fun s => ⟨hP0 s, hB0 s⟩, fun s => ⟨hP1 s, ?_⟩, fun t => ⟨hPl t, hend 0 hPl hA0 t⟩,
    fun t => ⟨hPr t, hend 1 hPr hA1 t⟩, fun x => ⟨hP x, hBP x⟩⟩
  exact eq_zero_of_exp_eq_one (ν := fun s => B (1, s)) (by fun_prop)
    (fun s => by rw [← hBP, hP1, hB]) (hend 0 hPl hA0 1) s

/-- **The trace of a capped surface goes to the trace of the matched one**, seen from one side, up
to a homotopy in the surface of the closure. The logarithm of the dual map goes along. -/
theorem IsMatching.exists_homotopy {G G' : KnotClosure K oZ} {a : C(unitInterval, G.closure.T)}
    {μ : G.M ≃ₜ G'.M} {e : Fin G.sutures.numAnnuli ≃ Fin G'.sutures.numAnnuli}
    {r : Fin G.sutures.numAnnuli → Circle} {τ : G.closure.T ≃ₜ G'.closure.T} {l : C(G.M, ℝ)}
    {m : C(Icc (-1 : ℝ) 1 × G.closure.T, ℝ)} (h : IsMatching G G' a μ e r τ l m) {f : G.M → ℝ}
    {g : ℝ → ℝ} (hh : IsHeight G.sutures f g) {c : Icc (-1 : ℝ) 1}
    (hc : (c : ℝ) = 1 ∨ (c : ℝ) = -1) {S : Type*} [TopologicalSpace S] {s : S → G.Y}
    (hs : IsEmbedding s) (hr : range s = G.closure.surface) {s' : S → G'.Y} {N : S → ℝ}
    (hM : ∀ p x, f x = c → G.closure.inclM x = s p → G'.closure.inclM (μ x) = s' p ∧ N p = l x)
    (hT : ∀ p y, G.closure.inclT (c, y) = s p →
      G'.closure.inclT (c, τ y) = s' p ∧ N p = m (c, y)) :
    ∃ (k : C(Circle, S)) (κ : C(Circle, G'.Y)) (H : C(unitInterval × Circle, G'.Y × ℝ)),
      Injective k ∧ range k = {p | G.cappedDual (s p) = 1} ∧ Injective κ ∧
        range κ = {y | G'.cappedDual y = 1} ∩ G'.closure.surface ∧
          (∀ z, H (0, z) = (s' (k z), N (k z))) ∧ (∀ z, H (1, z) = (κ z, 0)) ∧
            ∀ x, (H x).1 ∈ G'.closure.surface ∧
              G'.cappedDual (H x).1 = Complex.exp ((H x).2 * .I) := by
  obtain ⟨i, j, z, w, hij, h0, h1⟩ := h.exists_ends
  obtain ⟨T, h2⟩ := h.exists_isCappedFibre
  obtain ⟨T', h2'⟩ := h.exists_isCappedFibre'
  have hγ : G.sutures.tori = ∅ := let ⟨_, _, _, _, _, _, h, _⟩ := G.isKnotExterior; h
  have hγ' : G'.sutures.tori = ∅ := let ⟨_, _, _, _, _, _, h, _⟩ := G'.isKnotExterior; h
  have hh' := hh.comp_symm h.isSuturedHomeomorph
  obtain ⟨α, κ, hα, hα0, hα1, hαθ, hκi, hκr, hκ⟩ := h2.exists_trace hγ hh hij h0 h1 hc
  obtain ⟨α', κ', hα', hα0', hα1', hαθ', hκi', hκr', hκ'⟩ := h2'.exists_trace hγ' hh'
    (e.injective.ne hij) ((congrArg τ h0).trans (h.apply_edge i z))
    ((congrArg τ h1).trans (h.apply_edge j w)) hc
  have hl {i : Fin G.sutures.numAnnuli} {z : Circle} {t : unitInterval}
      (ht : a t = G.closure.edge i z) : l (G.sutures.collar i (z, (c : ℝ))) = 0 := by
    rw [h.apply_collar, ← ht, h.apply_arc]
  obtain ⟨P, B, hP0, hP1, hPl, hPr, hPB⟩ := exists_homotopy_log G' hh' hc
    (p := ⟨fun t => μ (α t), by fun_prop⟩) (q := α') (A := ⟨fun t => l (α t), by fun_prop⟩)
    (fun t => (congrArg f (μ.symm_apply_apply _)).trans (hα t)) hα'
    ((congrArg μ hα0).trans ((h.isSuturedHomeomorph.apply_collar i z c c.2).trans hα0'.symm))
    ((congrArg μ hα1).trans ((h.isSuturedHomeomorph.apply_collar j w c c.2).trans hα1'.symm))
    (fun t => (h.apply_inclM (α t)).trans (by rw [hαθ, one_mul]; rfl)) hαθ'
    ((congrArg l hα0).trans (hl h0)) ((congrArg l hα1).trans (hl h1))
  have hend {i : Fin G.sutures.numAnnuli} {z : Circle} {t : unitInterval} {x : G'.M}
      (ht : a t = G.closure.edge i z) (hx : μ (α t) = x)
      (hαt : α t = G.sutures.collar i (z, (c : ℝ))) :
      G'.closure.inclT (c, τ (a t)) = G'.closure.inclM x := by
    rw [ht, h.apply_edge, G'.closure.glue, ← hx, hαt]
    exact congrArg _ (h.isSuturedHomeomorph.apply_collar i z c c.2).symm
  obtain ⟨H, hH⟩ := exists_circleMap (X := G'.Y × ℝ)
    ⟨fun x : unitInterval × unitInterval => (G'.closure.inclT (c, τ (a x.2)), (0 : ℝ)), by fun_prop⟩
    ⟨fun x => (G'.closure.inclM (P x), B x), by fun_prop⟩
    (fun t => Prod.ext (hend h0 (hPl t).1.symm hα0) (hPl t).2.symm)
    (fun t => Prod.ext (hend h1 (hPr t).1.symm hα1) (hPr t).2.symm)
  have hκS (z : Circle) : ∃ p, s p = κ z := hr.superset (hκr.subset ⟨z, rfl⟩).2
  choose k hk using hκS
  refine ⟨⟨k, hs.continuous_iff.2 (κ.continuous.congr fun z => (hk z).symm)⟩, κ', H,
    fun z w hzw => hκi ?_, ?_, hκi', hκr', fun z => ?_, fun z => ?_, ?_⟩
  · rw [← hk, ← hk]
    exact congrArg s hzw
  · ext p
    constructor
    · rintro ⟨z, rfl⟩
      exact (congrArg G.cappedDual (hk z)).trans (hκr.subset ⟨z, rfl⟩).1
    · intro hp
      obtain ⟨z, hz⟩ := hκr.superset ⟨hp, hr.subset ⟨p, rfl⟩⟩
      exact ⟨z, hs.injective ((hk z).trans hz)⟩
  · obtain ⟨t, rfl | rfl⟩ := exists_eq_exp_pi_mul z
    · obtain ⟨h3, h4⟩ := hT _ _ ((hκ t).1.symm.trans (hk _).symm)
      rw [(hH 0 t).1]
      exact Prod.ext h3 ((h.apply_arc c t).symm.trans h4.symm)
    · obtain ⟨h3, h4⟩ := hM _ _ (hα t) ((hκ t).2.symm.trans (hk _).symm)
      rw [(hH 0 t).2]
      exact Prod.ext ((congrArg G'.closure.inclM (hP0 t).1).trans h3) ((hP0 t).2.trans h4.symm)
  · obtain ⟨t, rfl | rfl⟩ := exists_eq_exp_pi_mul z
    · rw [(hH 1 t).1, (hκ' t).1]
      rfl
    · rw [(hH 1 t).2, (hκ' t).2]
      exact Prod.ext (congrArg G'.closure.inclM (hP1 t).1) (hP1 t).2
  · rintro ⟨t, z⟩
    obtain ⟨u, rfl | rfl⟩ := exists_eq_exp_pi_mul z
    · rw [(hH t u).1]
      have h3 := hκr'.subset ⟨Circle.exp (Real.pi * u), rfl⟩
      rw [(hκ' u).1] at h3
      exact ⟨h3.2, h3.1.trans (by simp)⟩
    · rw [(hH t u).2]
      refine ⟨?_, (hPB _).2⟩
      have h3 : pieces G'.closure (.refl _) '' {x | piecesHeight (f ∘ μ.symm) g x = c} =
          G'.closure.surface := by
        rcases hc with hc | hc <;> rw [hc]
        exacts [image_pieces_top hh' _ _, image_pieces_bottom hh' _ _]
      exact h3.subset ⟨.inl (P (t, u)), (hPB _).1, rfl⟩

/-- **The gluing map of two matched closures carries the trace of the capped surface to itself**, up
to a homotopy on which the logarithm of the dual map is known. -/
theorem IsMatching.exists_trace {G G' : KnotClosure K oZ} {a : C(unitInterval, G.closure.T)}
    {μ : G.M ≃ₜ G'.M} {e : Fin G.sutures.numAnnuli ≃ Fin G'.sutures.numAnnuli}
    {r : Fin G.sutures.numAnnuli → Circle} {τ : G.closure.T ≃ₜ G'.closure.T} {l : C(G.M, ℝ)}
    {m : C(Icc (-1 : ℝ) 1 × G.closure.T, ℝ)} (h : IsMatching G G' a μ e r τ l m) {S : Type*}
    [TopologicalSpace S] {s : S → G.Y} (hs : IsEmbedding s) (hr : range s = G.closure.surface)
    {s' : S → G'.Y} (hs' : IsEmbedding s') (hr' : range s' = G'.closure.surface) (φ : S ≃ₜ S)
    {N N' : S → ℝ} (hN : Continuous N)
    (hM : ∀ p, ∀ x ∈ G.sutures.rPlus, G.closure.inclM x = s p →
      G'.closure.inclM (μ x) = s' p ∧ N p = l x)
    (hT : ∀ p, ∀ q : Icc (-1 : ℝ) 1 × G.closure.T, (q.1 : ℝ) = 1 → G.closure.inclT q = s p →
      G'.closure.inclT (q.1, τ q.2) = s' p ∧ N p = m q)
    (hM' : ∀ p, ∀ x ∈ G.sutures.rMinus, G.closure.inclM x = s p →
      G'.closure.inclM (μ x) = s' (φ p) ∧ N' p = l x)
    (hT' : ∀ p, ∀ q : Icc (-1 : ℝ) 1 × G.closure.T, (q.1 : ℝ) = -1 → G.closure.inclT q = s p →
      G'.closure.inclT (q.1, τ q.2) = s' (φ p) ∧ N' p = m q) :
    ∃ (k : C(Circle, S)) (ρ : Circle ≃ₜ Circle) (L : C(unitInterval × Circle, S))
      (w : C(unitInterval × Circle, ℝ)), Injective k ∧ range k = {p | G.cappedDual (s p) = 1} ∧
        (∀ z, L (0, z) = φ (k z) ∧ w (0, z) = N' (k z) - N (φ (k z))) ∧
          (∀ z, L (1, z) = k (ρ z) ∧ w (1, z) = 0) ∧
            ∀ x, G.cappedDual (s (L x)) = Complex.exp (w x * .I) := by
  have hγ : G.sutures.tori = ∅ := let ⟨_, _, _, _, _, _, h, _⟩ := G.isKnotExterior; h
  obtain ⟨f, g, hh⟩ := exists_isHeight hγ
  have hI (c : ℝ) (hc : c = 1 ∨ c = -1) : c ∈ Icc (-1 : ℝ) 1 := by
    rcases hc with rfl | rfl <;> norm_num
  have : T2Space S := hs.t2Space
  obtain ⟨k, κ, H, hk, hkr, hκ, hκr, hH0, hH1, hH⟩ := h.exists_homotopy hh
    (c := ⟨-1, hI _ (.inr rfl)⟩) (.inr rfl) hs hr (s' := s' ∘ φ) (N := N')
    (fun p x hx => hM' p x ((hh.eq_neg_one_iff x).1 hx)) fun p y => hT' p (_, y) rfl
  obtain ⟨k', κ', H', hk', hkr', hκ', hκr', hH0', hH1', hH'⟩ := h.exists_homotopy hh
    (c := ⟨1, hI _ (.inl rfl)⟩) (.inl rfl) hs hr (s' := s') (N := N)
    (fun p x hx => hM p x ((hh.eq_one_iff x).1 hx)) fun p y => hT p (_, y) rfl
  obtain ⟨ρ, hρ⟩ := Circle.exists_homeomorph_of_range_eq
    (κ'.continuous.isClosedEmbedding hκ').isEmbedding
    (κ.continuous.isClosedEmbedding hκ).isEmbedding (hκr'.trans hκr.symm)
  obtain ⟨ρ', hρ'⟩ := Circle.exists_homeomorph_of_range_eq
    (k.continuous.isClosedEmbedding hk).isEmbedding
    (k'.continuous.isClosedEmbedding hk').isEmbedding (hkr.trans hkr'.symm)
  -- the two homotopies, one after the other
  let E : Set (G'.Y × ℝ) :=
    {q | q.1 ∈ G'.closure.surface ∧ G'.cappedDual q.1 = Complex.exp (q.2 * .I)}
  let f₁ (t : unitInterval) : C(Circle, E) := ⟨fun z => ⟨H (t, z), hH _⟩, by fun_prop⟩
  let f₂ (t : unitInterval) : C(Circle, E) := ⟨fun z => ⟨H' (t, ρ z), hH' _⟩, by fun_prop⟩
  have h1 : (f₁ 0).Homotopic (f₁ 1) :=
    ⟨⟨⟨fun x => ⟨H x, hH x⟩, by fun_prop⟩, fun _ => rfl, fun _ => rfl⟩⟩
  have h2 : (f₂ 0).Homotopic (f₂ 1) :=
    ⟨⟨⟨fun x => ⟨H' (x.1, ρ x.2), hH' _⟩, by fun_prop⟩, fun _ => rfl, fun _ => rfl⟩⟩
  have h3 : f₁ 1 = f₂ 1 := ContinuousMap.ext fun z => Subtype.ext (by
    show H (1, z) = H' (1, ρ z)
    rw [hH1, hH1', hρ])
  obtain ⟨P⟩ := h1.trans (h3 ▸ h2.symm)
  have hP (x : unitInterval × Circle) : ∃ p, s' p = (P x).1.1 := hr'.superset (P x).2.1
  choose L hL using hP
  have hLc : Continuous L := hs'.continuous_iff.2
    ((show Continuous fun x => (P x).1.1 by fun_prop).congr fun x => (hL x).symm)
  -- the logarithms on the surface
  have hN' (p : S) : G'.cappedDual (s' p) = G.cappedDual (s p) * Complex.exp (N p * .I) := by
    rcases hr.subset ⟨p, rfl⟩ with ⟨x, hx, he⟩ | ⟨q, hq, he⟩
    · obtain ⟨h4, h5⟩ := hM p x hx he
      rw [← h4, ← he, h5, h.apply_inclM]
    · obtain ⟨h4, h5⟩ := hT p q hq he
      rw [← h4, ← he, h5, h.apply_inclT]
  refine ⟨k, ρ.trans ρ', ⟨L, hLc⟩, ⟨fun x => (P x).1.2 - N (L x), by fun_prop⟩, hk, hkr,
    fun z => ?_, fun z => ?_, fun x => ?_⟩
  · have h4 : (P (0, z)).1 = (s' (φ (k z)), N' (k z)) :=
      (congrArg Subtype.val (P.map_zero_left z)).trans (hH0 z)
    have h5 : L (0, z) = φ (k z) := hs'.injective ((hL _).trans (congrArg Prod.fst h4))
    exact ⟨h5, congrArg₂ (· - ·) (congrArg Prod.snd h4) (congrArg N h5)⟩
  · have h4 : (P (1, z)).1 = (s' (k' (ρ z)), N (k' (ρ z))) :=
      (congrArg Subtype.val (P.map_one_left z)).trans (hH0' (ρ z))
    have h5 : L (1, z) = k' (ρ z) := hs'.injective ((hL _).trans (congrArg Prod.fst h4))
    exact ⟨h5.trans (hρ' _), (congrArg₂ (· - ·) (congrArg Prod.snd h4) (congrArg N h5)).trans
      (sub_self _)⟩
  · have h4 := (P x).2.2
    rw [← hL, hN'] at h4
    show _ = Complex.exp (((P x).1.2 - N (L x) : ℝ) * .I)
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, ← h4]
    exact (mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)).symm

end FurtherProofs.InstantonKnot
