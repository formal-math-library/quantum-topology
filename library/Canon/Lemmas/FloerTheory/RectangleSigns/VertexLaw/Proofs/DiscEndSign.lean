/-
The sign of the equation at a disc of index one at an infinite end, on a multi-diagram.
-/
import Canon.Lemmas.FloerApplications.Signs.Proofs.DiskSignUnit
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.DiscPieceSign
import Canon.Lemmas.FloerAnalysis.TRI.RectangleAssociativity

/-!
# The disc at an infinite end of a multi-diagram

For data at an infinite end whose disc is regular of index one for a path of a pair of families,
the form of the data frames the disc cut off late.  Its sign in any coherent system over the paths
of the pair is the sign of the orbit, with a minus at the lower end (Ozsváth and Szabó, proof of
Theorem 8.16, with signs).

## Main results

* `FloerTheory.RectangleSigns.exists_cut_disc_sign_of_isRegularDisc`: the sign.
* `FloerTheory.RectangleSigns.exists_bijective_eval_of_isRegularDisc`: the completed equation.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Continuation FloerAnalysis.TR
open FarFloer.Signs

noncomputable section

namespace FloerTheory.RectangleSigns

/-- **The disc piece at an infinite end of a multi-diagram.**  Late cuts of the piece of a regular
disc of index one are as close as wished to it and give the form of the data the sign of the
orbit, with a minus at the lower end. -/
theorem exists_cut_disc_sign_of_isRegularDisc {N : ℕ} {D : MultiDiagram N}
    (Δ : MultiAnalyticData D) {i k : Fin N} (hik : i ≠ k) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤)
    {𝒥 : Set D.PathOn} (h𝒥 : ∀ Q, (Δ.pairData i k hik).IsPath Q → Q ∈ 𝒥)
    {G : Orientation.FramedTori (d := D.d) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve k))} (hG : G.ExtendsLocally)
    (o : CoherentOrientation 𝒥 (torus (range ∘ D.curve i)) (torus (range ∘ D.curve k)))
    {K : D.PathOn} (hK : (Δ.pairData i k hik).IsPath K) {v' w' : D.Generator i k}
    {φ : D.DiscClass v' w'}
    (hμ : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve k) φ 1)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve k)) v'.1 w'.1 φ)
    (hreg : IsRegularDisc p K (torus (range ∘ D.curve i)) (torus (range ∘ D.curve k)) v'.1 w'.1 u)
    {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve k)) v'.1 w'.1 φ) (huO : u ∈ O)
    {E : Type*} [MetricSpace E] {f₀ : SymmetricProductSpace D.Surface D.d → E}
    (hemb : Topology.IsEmbedding f₀) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace f₀
    ∀ {j : Bool} {Ta Tb Tc Td : Set (SymmetricProductSpace D.Surface D.d)}
      {x y z v w : SymmetricProductSpace D.Surface D.d}
      {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
      {J : RectangleFields D.Surface D.d} {h c₀ ρ R : ℝ}
      {Φ : Bool → (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
      {Ψ : Bool → (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
      {V : Bool → Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
      {W : Bool → Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
      {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)} {m : Bool → ℕ}
      {P : ∀ k, Punctured.PuncturedPiece (CR.realSubspace D.d) (hC k) p (Fin (m k) → ℝ)}
      {p₀ : ℝ × ℝ} {ℓ : (Fin D.d → ℂ) →L[ℝ] ℝ},
      IsVertexData j Ta Tb Tc Td x y z v w q u J K h c₀ ρ R Φ Ψ V W P p₀ ℓ →
      IsDiscChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve k)) v'.1 w'.1 (Φ !j) (Ψ !j)
        (V !j) (W !j) ρ R →
      ∀ δ > 0, ∃ N₀ : ℝ, ∀ n ≥ N₀, ∀ f : ℝ × ℝ → Fin D.d → ℂ,
        EqOn f (fun a => middleCutoff n a.2 • Punctured.rep (P !j).sol a) HeegaardFloer.strip →
        ∃ η : Punctured.PuncturedSections D.d (hC !j) p,
        EqOn (Punctured.rep η) f HeegaardFloer.strip ∧ IsDecayingSection ρ f ∧
        (∀ a ∈ HeegaardFloer.strip, n + 1 ≤ |a.2| → f a = 0) ∧
        (∀ a ∈ HeegaardFloer.strip, ‖f a‖ ≤ ρ / 4) ∧ ‖η - (P !j).sol‖ ≤ δ ∧
        (memberRep (Φ !j) (fun _ => K) f).IsOver φ ∧
        ∀ R', n + 1 < R' → R + 1 ≤ R' →
          (stillRep (memberRep (Φ !j) (fun _ => K) f) R').IsOver φ ∧
          (evalBorder p₀ ℓ).IsFraming ((stillRep (memberRep (Φ !j) (fun _ => K) f) R').operator K)
            (stripSections D.d) (stripTargets D.d) (stripForms D.d) ∧
          o.sign (x := v') (y := w') φ K (stillRep (memberRep (Φ !j) (fun _ => K) f) R')
              (evalBorder p₀ ℓ) =
            (bif j then -1 else 1) * o.diskSign (x := v') (y := w') K φ O := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace f₀
  intro j Ta Tb Tc Td x y z v w q J h c₀ ρ R Φ Ψ V W C hC m P p₀ ℓ H hc δ hδ
  obtain ⟨hJc, hwu, -, hhol⟩ := id hu
  obtain ⟨hsm, hends⟩ := TR.hasSmoothDiscs (Δ.pairData i k hik) v' w' ⟨K, hK⟩ u
    (TR.mem_moduliSpace_iff_isDisc.1 hu).1
  have hne := D.exists_ne_of_index_one hik hμ hu
  obtain ⟨ξ, hξ, hb, -⟩ := H.isSectionOf_disc
  have hρ := hc.radius_pos
  have hnear : ∀ a ∈ HeegaardFloer.strip, (a, stripForm u a) ∈ W (!j) ∧
      ‖Ψ (!j) (a, stripForm u a)‖ ≤ ρ / 2 / 2 := fun a ha =>
    ⟨(hξ.eq_inverse hc ha).1, (hξ.eq_inverse hc ha).2.symm ▸ hb a⟩
  obtain ⟨Kj, hW⟩ := GLUA.exists_isJetSpace_stripBoundarySpace (V := Fin D.d → ℂ) hp hp'
    (CR.realSubspace D.d) (CR.realSubspace D.d)
  obtain ⟨J₀, ⟨-, -, -, hdiag, -, -, hg⟩, -⟩ := (Δ.pairData i k hik).exists_isNearlySymmetric
  have hscaled : ∀ c ∈ Icc (0 : ℝ) 1,
      (Δ.pairData i k hik).IsPath (Scaling.scaledPath (fun _ _ => c) K) := fun c hc =>
    Scaling.isNearlySymmetricPathFor_scaledPath hdiag hg hK contMDiffOn_const fun _ _ _ => hc
  refine H.exists_cut_disc_sign (o := o) (hW := hW) ?_ hG hp hp'
    (isStraightJoining_const (Δ.pairData i k hik).toNearlySymmetricData hK 0) (h𝒥 K hK)
    (fun c hc => h𝒥 _ (hscaled c hc)) hu hsm hends hne hO huO hc
    (GLUA.surjective_and_finrank_ker_deriv_of_isClampedChart
      (A := Δ.pairData i k hik) (J := ⟨K, hK⟩) hp hp' ((Δ.pairData i k hik).hasDiscIndex hp hp')
      hμ hu hreg hc hW (half_lt_self hρ) hnear) hδ
  refine h𝒥 _ (?_ : (Δ.pairData i k hik).IsPath _)
  exact Orientation.scaledPath_zero (d := D.d)
    (X := SymmetricProductSpace D.Surface D.d) K ▸ hscaled 0 (left_mem_Icc.2 zero_le_one)

/-- **The form of the data completes the linearised equation of the disc.** -/
theorem exists_bijective_eval_of_isRegularDisc {N : ℕ} {D : MultiDiagram N}
    (Δ : MultiAnalyticData D) {i k : Fin N} (hik : i ≠ k) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤)
    {K : D.PathOn} (hK : (Δ.pairData i k hik).IsPath K) {v' w' : D.Generator i k}
    {φ : D.DiscClass v' w'}
    (hμ : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve k) φ 1)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve k)) v'.1 w'.1 φ)
    (hreg : IsRegularDisc p K (torus (range ∘ D.curve i)) (torus (range ∘ D.curve k)) v'.1 w'.1 u)
    {E : Type*} [MetricSpace E] {f₀ : SymmetricProductSpace D.Surface D.d → E}
    (hemb : Topology.IsEmbedding f₀) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace f₀
    ∀ {j : Bool} {Ta Tb Tc Td : Set (SymmetricProductSpace D.Surface D.d)}
      {x y z v w : SymmetricProductSpace D.Surface D.d}
      {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
      {J : RectangleFields D.Surface D.d} {h c₀ ρ R : ℝ}
      {Φ : Bool → (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
      {Ψ : Bool → (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
      {V : Bool → Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
      {W : Bool → Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
      {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)} {m : Bool → ℕ}
      {P : ∀ k, Punctured.PuncturedPiece (CR.realSubspace D.d) (hC k) p (Fin (m k) → ℝ)}
      {p₀ : ℝ × ℝ} {ℓ : (Fin D.d → ℂ) →L[ℝ] ℝ},
      IsVertexData j Ta Tb Tc Td x y z v w q u J K h c₀ ρ R Φ Ψ V W P p₀ ℓ →
      IsDiscChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve k)) v'.1 w'.1 (Φ !j) (Ψ !j)
        (V !j) (W !j) ρ R →
      ∃ ξ : StripSections D.d p, EqOn (Punctured.rep (P !j).sol) (CR.rep ξ) HeegaardFloer.strip ∧
        Function.Bijective fun e : StripSections D.d p =>
          (fderiv ℝ (equation (p := p) (Φ !j) fun _ => K) ξ e, ℓ (CR.rep e p₀)) := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace f₀
  intro j Ta Tb Tc Td x y z v w q J h c₀ ρ R Φ Ψ V W C hC m P p₀ ℓ H hc
  obtain ⟨hsm, hends⟩ := TR.hasSmoothDiscs (Δ.pairData i k hik) v' w' ⟨K, hK⟩ u
    (TR.mem_moduliSpace_iff_isDisc.1 hu).1
  obtain ⟨w₀, hw₀, hv⟩ := H.exists_hasDerivAt_translate
  obtain ⟨ξ, hξ, hb, hsol⟩ := H.isSectionOf_disc
  have hρ := hc.radius_pos
  have hnear : ∀ a ∈ HeegaardFloer.strip, (a, stripForm u a) ∈ W (!j) ∧
      ‖Ψ (!j) (a, stripForm u a)‖ ≤ ρ / 2 / 2 := fun a ha =>
    ⟨(hξ.eq_inverse hc ha).1, (hξ.eq_inverse hc ha).2.symm ▸ hb a⟩
  obtain ⟨Kj, hW⟩ := GLUA.exists_isJetSpace_stripBoundarySpace (V := Fin D.d → ℂ) hp hp'
    (CR.realSubspace D.d) (CR.realSubspace D.d)
  exact ⟨ξ, hsol, bijective_of_hasDerivAt (hW := hW) hp hp' hu hsm hends
    (D.exists_ne_of_index_one hik hμ hu) hc (half_pos hρ) (half_lt_self hρ) hξ hb
    (GLUA.surjective_and_finrank_ker_deriv_of_isClampedChart
      (A := Δ.pairData i k hik) (J := ⟨K, hK⟩) hp hp' ((Δ.pairData i k hik).hasDiscIndex hp hp')
      hμ hu hreg hc hW (half_lt_self hρ) hnear)
    ⟨Ioo_subset_Icc_self H.point, mem_univ _⟩ hv
    (mul_ne_zero (by cases j <;> norm_num) hw₀.ne')⟩

end FloerTheory.RectangleSigns

end
