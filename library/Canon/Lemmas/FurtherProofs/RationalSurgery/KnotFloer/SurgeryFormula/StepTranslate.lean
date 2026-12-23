/-
The map of a move of a curve is injective on hat homology when a translate takes it back.
-/
import Canon.Lemmas.FloerAnalysis.HS.QuadrupleChoice
import Canon.Lemmas.FloerAnalysis.HS.SmallTranslateIso
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.LevelEquivalence
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.EndClassAlgebra
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.EndClassQuadruple
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.TwistedEntries
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.WeightedNaturalityMiddle

/-!
# The translate quadruple of a step

In a quadruple let the chains `u`, `u'` be cycles of the pairs `(1, 2)`, `(2, 3)` and let their
product have coefficient one at a generator `θ''` whose map is one at the translates `e x` and has
no cycle off them.  The composite of the maps of `u` and `u'` is homotopic to the map of their
product, which is then bijective, so the map of `u` is injective on hat homology.  The paths of
the two pairs and of the cycle, and the family over the triangle, are any in some generic sets:
those of the other pairs and triples are chosen in the proof.  When both directions of a step
have translates, the two maps are bijective by the ranks.

## Main results

* `KnotFloer.SurgeryFormula.exists_generic_injective_of_translate`: the injectivity.
* `KnotFloer.SurgeryFormula.reflects_middleMoveMap`: the same for the coefficients of a move of
  the middle family.
* `KnotFloer.SurgeryFormula.isHatBijective_of_injective`: bijectivity from both directions.
-/

noncomputable section

open Set Function HeegaardFloer Finsupp FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
open scoped Manifold TensorProduct Topology

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula

section Algebra

variable {G₁ G₂ G₃ : Type*} {δ₁ : (G₁ →₀ ZMod 2) →ₗ[ZMod 2] (G₁ →₀ ZMod 2)}
  {δ₂ : (G₂ →₀ ZMod 2) →ₗ[ZMod 2] (G₂ →₀ ZMod 2)}
  {δ₃ : (G₃ →₀ ZMod 2) →ₗ[ZMod 2] (G₃ →₀ ZMod 2)}

/-- With a cycle in the second argument a chain map of two variables is a chain map. -/
private theorem flip_comm
    {f : (G₁ →₀ ZMod 2) ⊗[ZMod 2] (G₂ →₀ ZMod 2) →ₗ[ZMod 2] (G₃ →₀ ZMod 2)}
    (hf : δ₃ ∘ₗ f = f ∘ₗ tensorDifferential δ₁ δ₂) {u : G₂ →₀ ZMod 2} (hu : δ₂ u = 0) :
    (f ∘ₗ (TensorProduct.mk (ZMod 2) _ _).flip u) ∘ₗ δ₁ =
      δ₃ ∘ₗ f ∘ₗ (TensorProduct.mk (ZMod 2) _ _).flip u := by
  refine LinearMap.ext fun v => ?_
  have h := LinearMap.congr_fun hf (v ⊗ₜ u)
  simp only [LinearMap.comp_apply, tensorDifferential, LinearMap.add_apply,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, hu, TensorProduct.tmul_zero, add_zero] at h
  exact h.symm

/-- **The first of two maps whose composite is triangular up to homotopy** reflects boundaries. -/
theorem mem_range_of_triangular [Finite G₁] {f : (G₁ →₀ ZMod 2) →ₗ[ZMod 2] (G₂ →₀ ZMod 2)}
    {g : (G₂ →₀ ZMod 2) →ₗ[ZMod 2] (G₃ →₀ ZMod 2)}
    {k φ : (G₁ →₀ ZMod 2) →ₗ[ZMod 2] (G₃ →₀ ZMod 2)} (hf : f ∘ₗ δ₁ = δ₂ ∘ₗ f)
    (hg : g ∘ₗ δ₂ = δ₃ ∘ₗ g) (hφ : φ ∘ₗ δ₁ = δ₃ ∘ₗ φ)
    (homotopy : δ₃ ∘ₗ k + k ∘ₗ δ₁ = g ∘ₗ f - φ) (e : G₁ ≃ G₃) {R : G₁ → G₁ → Prop}
    (acyclic : ∀ x, ¬ Relation.TransGen R x x) (one : ∀ x, φ (single x 1) (e x) = 1)
    (off : ∀ x y, x ≠ y → φ (single x 1) (e y) ≠ 0 → R x y) {v : G₁ →₀ ZMod 2} (hv : δ₁ v = 0)
    (hfv : f v ∈ LinearMap.range δ₂) : v ∈ LinearMap.range δ₁ := by
  have hb : Bijective φ := HS.bijective_of_acyclic e φ one fun x h =>
    acyclic x (Relation.TransGen.mono (fun a b hab => off a b hab.1 hab.2) _ _ h)
  have hinj := (bijective_homologyMap_of_bijective hφ hb).injective
  rw [← homologyMap_eq_of_homotopic (comp_comm hf hg) hφ k homotopy, homologyMap_comp hf hg,
    LinearMap.coe_comp] at hinj
  refine homologyMk_eq_zero_iff.1 (hinj.of_comp (a₁ := homologyMk δ₁ ⟨v, hv⟩) (a₂ := 0) ?_)
  rw [map_zero, homologyMap_homologyMk, homologyMk_eq_zero_iff]
  exact hfv

end Algebra

section Quadruple

variable {Q : MultiDiagram 4} (Δ : MultiAnalyticData Q)

/-- **A translate shows the move injective.**  For paths in some generic sets near the complex
structure and a generic family over the triangle of the move, the map of `u` commutes with the
differentials and reflects boundaries. -/
theorem exists_generic_injective_of_translate {u : Q.Generator 1 2 →₀ ZMod 2}
    {u' : Q.Generator 2 3 →₀ ZMod 2} {θ'' : Q.Generator 1 3}
    {e : Q.Generator 0 1 ≃ Q.Generator 0 3}
    (acyclic : ∀ x, ¬ Relation.TransGen (TriangleStep e) x x)
    (hdiag : ∀ (x : Q.Generator 0 1) (v : Q.Generator 1 3) (f : Q.Surface → ℤ), v ≠ θ'' →
      HS.IsTriangleDomain (Q.curve 0) (Q.curve 1) (Q.curve 3) x.1 v.1 (e x).1 f →
      (∀ p ∈ range Q.w, f p = 0) →
      ¬ ∀ p ∈ (univ \ (Manifold3.circleSet (Q.curve 0) ∪ Manifold3.circleSet (Q.curve 1))) \
        Manifold3.circleSet (Q.curve 3), 0 ≤ f p)
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin Q.d → ℂ) (SymmetricProductSpace Q.Surface Q.d))}
    (hO : O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace Q.Surface Q.d)))
    (cycle₁₂ : (Δ.pairData 1 2 (by decide)).HoldsForGenericPath fun J =>
      (Q.pair 1 2 (by decide)).hatDifferential J u = 0)
    (cycle₂₃ : (Δ.pairData 2 3 (by decide)).HoldsForGenericPath fun J =>
      (Q.pair 2 3 (by decide)).hatDifferential J u' = 0)
    (htop : ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 1 2 (by decide)).IsPath J₁ →
      (Δ.pairData 2 3 (by decide)).IsPath J₂ → (Δ.pairData 1 3 (by decide)).IsPath J₃ →
      ∀ P, HoldsForGenericTriangleFamily (range ∘ Q.curve 1) (range ∘ Q.curve 2)
          (range ∘ Q.curve 3) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
        ∃ K, P K ∧ triangleMap (range ∘ Q.curve 1) (range ∘ Q.curve 2) (range ∘ Q.curve 3) Q.w K
          (u ⊗ₜ u') θ'' = 1)
    (hone : ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
      (Δ.pairData 1 3 (by decide)).IsPath J₂ → (Δ.pairData 0 3 (by decide)).IsPath J₃ →
      ∀ P, HoldsForGenericTriangleFamily (range ∘ Q.curve 0) (range ∘ Q.curve 1)
          (range ∘ Q.curve 3) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
        ∃ K, P K ∧ ∀ x, triangleMap (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 3)
          Q.w K (single x 1 ⊗ₜ single θ'' 1) (e x) = 1)
    (htri : Δ.HoldsForGenericPaths fun J =>
      Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts Q ∅ J K) :
    ∃ G₁ G G₂ : (ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
        TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x) → Prop,
      (Δ.pairData 0 1 (by decide)).HoldsForGenericPath G₁ ∧
      (Δ.pairData 1 2 (by decide)).HoldsForGenericPath G ∧
      (Δ.pairData 0 2 (by decide)).HoldsForGenericPath G₂ ∧
      ∀ J₁ ∈ O, ∀ J ∈ O, ∀ J₂, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
        (Δ.pairData 1 2 (by decide)).IsPath J → (Δ.pairData 0 2 (by decide)).IsPath J₂ →
        G₁ J₁ → G J → G₂ J₂ →
        HoldsForGenericTriangleFamily (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2)
          Δ.marked Δ.nearDiagonal Δ.metric J₁ J J₂ fun K =>
            let f := triangleMap (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2) Q.w K
              ∘ₗ (TensorProduct.mk (ZMod 2) _ _).flip u
            f ∘ₗ (Q.pair 0 1 (by decide)).hatDifferential J₁ =
                (Q.pair 0 2 (by decide)).hatDifferential J₂ ∘ₗ f ∧
              ∀ v, (Q.pair 0 1 (by decide)).hatDifferential J₁ v = 0 →
                f v ∈ LinearMap.range ((Q.pair 0 2 (by decide)).hatDifferential J₂) →
                v ∈ LinearMap.range ((Q.pair 0 1 (by decide)).hatDifferential J₁) := by
  classical
  obtain ⟨S, hS, hT⟩ := htri
  obtain ⟨G, hG, hGd, hGc⟩ := cycle₁₂
  obtain ⟨G', hG', hGd', hGc'⟩ := cycle₂₃
  let C : Fin 2 → ∀ i j : Fin 4, i < j → (ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x) → Prop :=
    ![fun i j _ J => S i j J, fun i j _ J => i = 2 → j = 3 →
      (Q.pair 2 3 (by decide)).hatDifferential J u' = 0]
  have hC : ∀ a i j (h : i < j), (Δ.pairData i j h.ne).HoldsForGenericPath (C a i j h) := by
    intro a i j h
    fin_cases a
    · exact hS i j h
    · show (Δ.pairData i j h.ne).HoldsForGenericPath fun J => _
      by_cases e₁ : i = 2 ∧ j = 3
      · obtain ⟨rfl, rfl⟩ := e₁
        exact ⟨G', hG', hGd', fun J hJ _ _ => hGc' J hJ⟩
      · exact HS.holdsForGenericPath_of_forall _ fun J a b => absurd ⟨a, b⟩ e₁
  obtain ⟨J', hJ'⟩ := HS.exists_paths Δ hO C hC
  refine ⟨S 0 1, fun J => ∀ a : Bool,
      if a then S 1 2 J else (Q.pair 1 2 (by decide)).hatDifferential J u = 0, S 0 2,
    hS 0 1 (by decide), (Δ.pairData 1 2 (by decide)).holdsForGenericPath_forall fun a => by
      cases a
      · exact ⟨G, hG, hGd, hGc⟩
      · exact hS 1 2 (by decide), hS 0 2 (by decide), ?_⟩
  intro J₁ hJ₁O J hJO J₂ hJ₁ hJ hJ₂ g₁ g g₂
  have gS : S 1 2 J := by simpa using g true
  have gu : (Q.pair 1 2 (by decide)).hatDifferential J u = 0 := by simpa using g false
  -- the given paths with the chosen ones
  let P : Fin 4 → Fin 4 → (ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x) :=
    fun i j => if i = 0 ∧ j = 1 then J₁ else if i = 1 ∧ j = 2 then J
      else if i = 0 ∧ j = 2 then J₂ else J' i j
  have hP : ∀ i j (h : i < j), (Δ.pairData i j h.ne).IsPath (P i j) ∧ S i j (P i j) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first
      | exact absurd h (by decide)
      | exact ⟨hJ₁, g₁⟩
      | exact ⟨hJ, gS⟩
      | exact ⟨hJ₂, g₂⟩
      | exact ⟨(hJ' _ _ h).2.1, (hJ' _ _ h).2.2 0⟩
  obtain ⟨F, hF, hQ⟩ := hT P fun i j h => (hP i j h).2
  intro T hT'
  obtain ⟨hex, W, hW, hWd, hWF⟩ := hF 0 1 2 (by decide) (by decide) T hT'
  refine ⟨hex, W, hW, hWd, fun K hK => ?_⟩
  obtain ⟨K', hK'⟩ := HS.exists_families Δ (fun i j h => (hP i j h).1) (fun _ : Unit => F)
    fun _ i j l a b => hF i j l a b
  obtain ⟨K₃, hK₃, hK₃top⟩ := htop _ hJO _ (hJ' 2 3 (by decide)).1 _ (hJ' 1 3 (by decide)).1 hJ
    (hJ' 2 3 (by decide)).2.1 (hJ' 1 3 (by decide)).2.1 _ (hF 1 2 3 (by decide) (by decide))
  obtain ⟨K₄, ⟨hK₄, T', hfam⟩, hK₄one⟩ := hone _ hJ₁O _ (hJ' 1 3 (by decide)).1 _
    (hJ' 0 3 (by decide)).1 hJ₁ (hJ' 1 3 (by decide)).2.1 (hJ' 0 3 (by decide)).2.1
    (fun K => F 0 1 3 K ∧ ∃ T, IsTriangleFamily (range ∘ Q.curve 0) (range ∘ Q.curve 1)
      (range ∘ Q.curve 3) Δ.marked Δ.nearDiagonal Δ.metric J₁ (J' 1 3) (J' 0 3) T K)
    fun T hT' => ⟨(hF 0 1 3 (by decide) (by decide) T hT').1,
      (hF 0 1 3 (by decide) (by decide) T hT').2.imp fun W hW =>
        ⟨hW.1, hW.2.1, fun K hK => ⟨hW.2.2 K hK, T, K.2⟩⟩⟩
  set L : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x :=
    fun i j l => if i = 0 ∧ j = 1 ∧ l = 2 then K.1 else if i = 1 ∧ j = 2 ∧ l = 3 then K₃
      else if i = 0 ∧ j = 1 ∧ l = 3 then K₄ else K' i j l with hLdef
  have hL : ∀ i j l, i < j → j < l → F i j l (L i j l) := by
    intro i j l hij hjl
    fin_cases i <;> fin_cases j <;> fin_cases l <;> first
      | exact absurd hij (by decide)
      | exact absurd hjl (by decide)
      | exact hWF K hK
      | exact hK₃
      | exact hK₄
      | exact hK' () _ _ _ hij hjl
  obtain ⟨hchain, H, -, hH⟩ := hQ L L hL hL _ (HS.isLevelSystem_zero Q)
  have hu' : (Q.pair 2 3 (by decide)).hatDifferential (P 2 3) u' = 0 :=
    (hJ' 2 3 (by decide)).2.2 1 rfl rfl
  set w := HS.tri Q L 1 2 3 (u ⊗ₜ u') with hw
  have hcyc : (Q.pair 1 3 (by decide)).hatDifferential (P 1 3) w = 0 := by
    have h := LinearMap.congr_fun (hchain 1 2 3 (by decide) (by decide)).1 (u ⊗ₜ u')
    simp only [LinearMap.comp_apply, tensorDifferential, LinearMap.add_apply,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul] at h
    rw [show P 1 2 = J from rfl, gu, hu'] at h
    simpa using h
  have c₁ : (HS.tri Q L 0 1 2 ∘ₗ (TensorProduct.mk (ZMod 2) _ _).flip u) ∘ₗ
        (Q.pair 0 1 (by decide)).hatDifferential (P 0 1) =
      (Q.pair 0 2 (by decide)).hatDifferential (P 0 2) ∘ₗ
        (HS.tri Q L 0 1 2 ∘ₗ (TensorProduct.mk (ZMod 2) _ _).flip u) :=
    flip_comm (hchain 0 1 2 (by decide) (by decide)).1 gu
  have : Finite (Q.Generator 0 1) := (Q.pair 0 1 (by decide)).finite_generator
  refine ⟨c₁, fun v hv hfv => mem_range_of_triangular c₁
    (flip_comm (hchain 0 2 3 (by decide) (by decide)).1 hu')
    (flip_comm (hchain 0 1 3 (by decide) (by decide)).1 hcyc)
    (k := H ∘ₗ (TensorProduct.mk (ZMod 2) ((Q.Generator 0 1 →₀ ZMod 2) ⊗[ZMod 2]
      (Q.Generator 1 2 →₀ ZMod 2)) (Q.Generator 2 3 →₀ ZMod 2)).flip u' ∘ₗ
        (TensorProduct.mk (ZMod 2) (Q.Generator 0 1 →₀ ZMod 2)
          (Q.Generator 1 2 →₀ ZMod 2)).flip u) ?_ e acyclic ?_ ?_ hv hfv⟩
  · refine LinearMap.ext fun v => ?_
    have h := LinearMap.congr_fun hH ((v ⊗ₜ u) ⊗ₜ u')
    simp only [tensorDifferential, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.assoc_tmul] at h
    rw [show P 1 2 = J from rfl, gu, hu'] at h
    simp only [TensorProduct.tmul_zero, add_zero] at h
    exact h.symm
  -- the entries of the map with the product
  all_goals
    have hentry : ∀ x y, HS.tri Q L 0 1 3 (single x 1 ⊗ₜ w) (e y) =
        ∑ v ∈ w.support, w v * HS.slot (HS.tri Q L 0 1 3) v (single x 1) (e y) := fun x y =>
      Counts.apply_eq_sum_support
        (HS.tri Q L 0 1 3 ∘ₗ TensorProduct.mk (ZMod 2) _ _ (single x 1)) w _
    have ffam : IsTriangleFamily (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 3)
        Δ.marked Δ.nearDiagonal Δ.metric (P 0 1) (P 1 3) (P 0 3) T' (L 0 1 3) := hfam
    have hstep : ∀ (x : Q.Generator 0 1) (v : Q.Generator 1 3) (y : Q.Generator 0 1),
        HS.slot (HS.tri Q L 0 1 3) v (single x 1) (e y) ≠ 0 →
        ∃ f, HS.IsTriangleDomain (Q.curve 0) (Q.curve 1) (Q.curve 3) x.1 v.1 (e y).1 f ∧
          (∀ p ∈ range Q.w, f p = 0) ∧
          ∀ p ∈ (univ \ (Manifold3.circleSet (Q.curve 0) ∪ Manifold3.circleSet (Q.curve 1))) \
            Manifold3.circleSet (Q.curve 3), 0 ≤ f p := fun x v y h => by
      obtain ⟨z, ψ, hψ, -, hz⟩ := exists_mem_rigidTriangles_of_slot_ne_zero (by decide) h
      obtain ⟨f, hf, hfw, hnn, -⟩ := HS.exists_nonneg_domain_of_mem_moduli Δ ffam hψ hz
      exact ⟨f, hf, hfw, hnn⟩
  · intro x
    show HS.tri Q L 0 1 3 (single x 1 ⊗ₜ w) (e x) = 1
    have ftop : w θ'' = 1 := by simpa [hw, hLdef, HS.tri] using hK₃top
    have fone : HS.slot (HS.tri Q L 0 1 3) θ'' (single x 1) (e x) = 1 := by
      simpa [hLdef, HS.tri, HS.slot_apply] using hK₄one x
    rw [hentry, Finset.sum_eq_single_of_mem θ''
      (mem_support_iff.2 (by rw [ftop]; exact one_ne_zero)) fun v _ hv => ?_, ftop, fone, one_mul]
    by_contra hne
    obtain ⟨f, hf, hfw, hnn⟩ := hstep x v x (right_ne_zero_of_mul hne)
    exact hdiag x v f hv hf hfw hnn
  · intro x y hxy h
    change HS.tri Q L 0 1 3 (single x 1 ⊗ₜ w) (e y) ≠ 0 at h
    rw [hentry] at h
    obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨f, hf, hfw, hnn⟩ := hstep x v y (right_ne_zero_of_mul hv)
    exact ⟨hxy, v.1, f, hf, hfw, hnn⟩

end Quadruple

section Bridge

open HeegaardFloer.CurveFamily FloerAnalysis.FlavourLevels _root_.FloerAnalysis.Weighted
open FloerAnalysis.Degeneration (Gen exponent)

variable {N m : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] {d : ℕ} {α δ δ' : Fin d → Circle → S} {w : Fin 3 → S} {b : ℕ}
  [Subsingleton (Fin b)] (w' : Fin b → S) (i₀ : Fin b)
  {Jαδ Jδδ' Jαδ' : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {κ : Type*} [Fintype κ] {θ : κ → Gen δ δ'}

/-- **The coefficients of a move at multiplicity zero.**  When the hat map of the sum of the
corners commutes with the differentials and reflects boundaries, so do on the hat level the
coefficients of the map of the move at the label zero. -/
theorem reflects_middleMoveMap (hN : 0 < N) (h₀ : IsCurveFamily α) (h₁ : IsCurveFamily δ)
    (h₂ : IsCurveFamily δ') (h₀₁ : Crosses α δ) (h₁₂ : Crosses δ δ') (h₀₂ : Crosses α δ')
    [Fintype (Gen α δ)] [Fintype (Gen α δ')] (hw : w' i₀ = w 0)
    (hold : DiscEnds (baseValue N) α δ w Jαδ) (hnew : DiscEnds (baseValue N) α δ' w Jαδ')
    (hmove : TriangleEnds (baseValue N) α δ δ' w Jαδ Jδδ' Jαδ' K)
    (label_old : ∀ x y (t : Degeneration.Disc α δ Jαδ x y),
      exponent α δ w t.1.1 1 = exponent α δ w t.1.1 2)
    (label_new : ∀ x y (t : Degeneration.Disc α δ' Jαδ' x y),
      exponent α δ' w t.1.1 1 = exponent α δ' w t.1.1 2)
    (label_move : ∀ i x v (t : Triangle α δ δ' K x (θ i) v),
      triangleExponent α δ δ' w t.1.1 1 = triangleExponent α δ δ' w t.1.1 2)
    (hcomm : (triangleMap (range ∘ α) (range ∘ δ) (range ∘ δ') w' K ∘ₗ
          (TensorProduct.mk (ZMod 2) _ _).flip (∑ i, single (θ i) 1)) ∘ₗ
        hatFloerDifferential SymmetricProductSpace.mk (range ∘ α) (range ∘ δ) w' w' Jαδ =
      hatFloerDifferential SymmetricProductSpace.mk (range ∘ α) (range ∘ δ') w' w' Jαδ' ∘ₗ
        triangleMap (range ∘ α) (range ∘ δ) (range ∘ δ') w' K ∘ₗ
          (TensorProduct.mk (ZMod 2) _ _).flip (∑ i, single (θ i) 1))
    (hrefl : ∀ v,
      hatFloerDifferential SymmetricProductSpace.mk (range ∘ α) (range ∘ δ) w' w' Jαδ v = 0 →
      triangleMap (range ∘ α) (range ∘ δ) (range ∘ δ') w' K (v ⊗ₜ ∑ i, single (θ i) 1) ∈
        LinearMap.range
          (hatFloerDifferential SymmetricProductSpace.mk (range ∘ α) (range ∘ δ') w' w' Jαδ') →
      v ∈ LinearMap.range
        (hatFloerDifferential SymmetricProductSpace.mk (range ∘ α) (range ∘ δ) w' w' Jαδ)) :
    levelMap (coefficientsAt (middleMoveMap N m α δ δ' w K θ)) Flavour.hat.levels ∘ₗ
          levelMap (coefficientsAt (middleDifferential N m α δ w Jαδ)) Flavour.hat.levels =
        levelMap (coefficientsAt (middleDifferential N m α δ' w Jαδ')) Flavour.hat.levels ∘ₗ
          levelMap (coefficientsAt (middleMoveMap N m α δ δ' w K θ)) Flavour.hat.levels ∧
      ∀ v, levelMap (coefficientsAt (middleDifferential N m α δ w Jαδ)) Flavour.hat.levels v = 0 →
        levelMap (coefficientsAt (middleMoveMap N m α δ δ' w K θ)) Flavour.hat.levels v ∈
          LinearMap.range
            (levelMap (coefficientsAt (middleDifferential N m α δ' w Jαδ')) Flavour.hat.levels) →
        v ∈ LinearMap.range
          (levelMap (coefficientsAt (middleDifferential N m α δ w Jαδ)) Flavour.hat.levels) := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have hd : ∀ x y, hatFloerDifferential SymmetricProductSpace.mk (range ∘ α) (range ∘ δ) w' w' Jαδ
      (single x 1) y = coefficientsAt (middleDifferential N m α δ w Jαδ) x y 0 := fun x y => by
    rw [MinusTriangle.levelCount_zero w' i₀ Jαδ x y, hw]
    exact (TwistedInputs.twistedCoeff_discSum h₀ h₁ h₀₁ hold.off (hold.finite x y)
      (hold.nonneg x y) (fun t => by rw [label_old x y t, sub_self]) hN').symm
  have hd' : ∀ x y, hatFloerDifferential SymmetricProductSpace.mk (range ∘ α) (range ∘ δ') w' w'
      Jαδ' (single x 1) y = coefficientsAt (middleDifferential N m α δ' w Jαδ') x y 0 :=
    fun x y => by
    rw [MinusTriangle.levelCount_zero w' i₀ Jαδ' x y, hw]
    exact (TwistedInputs.twistedCoeff_discSum h₀ h₂ h₀₂ hnew.off (hnew.finite x y)
      (hnew.nonneg x y) (fun t => by rw [label_new x y t, sub_self]) hN').symm
  have hf : ∀ x v, (triangleMap (range ∘ α) (range ∘ δ) (range ∘ δ') w' K ∘ₗ
      (TensorProduct.mk (ZMod 2) _ _).flip (∑ i, single (θ i) 1)) (single x 1) v =
        coefficientsAt (middleMoveMap N m α δ δ' w K θ) x v 0 := fun x v => by
    rw [show (triangleMap (range ∘ α) (range ∘ δ) (range ∘ δ') w' K ∘ₗ
        (TensorProduct.mk (ZMod 2) _ _).flip (∑ i, single (θ i) 1)) (single x 1) =
        triangleMap (range ∘ α) (range ∘ δ) (range ∘ δ') w' K
          (single x 1 ⊗ₜ ∑ i, single (θ i) 1) from rfl, TensorProduct.tmul_sum, map_sum,
      Finsupp.finsetSum_apply]
    simp only [coefficientsAt, middleMoveMap, Matrix.of_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TwistedInputs.twistedCoeff_triangleSum h₀ h₁ h₂ h₀₁ h₁₂ h₀₂ hmove (label_move i x v) hN',
      ← hw, ← MinusTriangle.triangleLevelCount_zero w' i₀ K x (θ i) v, HS.slot_apply]
  have hneg : ∀ {X Y : Type _} (M : Matrix X Y (TwistedRing N m)) x y n,
      n < 0 → coefficientsAt M x y n = 0 := fun M x y n hn => twistedCoeff_of_neg hn _ _
  have ec := levelMap_hatLevelEquiv (hneg (middleDifferential N m α δ w Jαδ)) (Equiv.refl _)
    (Equiv.refl _) hd
  have ec' := levelMap_hatLevelEquiv (hneg (middleDifferential N m α δ' w Jαδ')) (Equiv.refl _)
    (Equiv.refl _) hd'
  have ef := levelMap_hatLevelEquiv (hneg (middleMoveMap N m α δ δ' w K θ)) (Equiv.refl _)
    (Equiv.refl _) hf
  refine ⟨LinearMap.ext fun a => ?_, fun a ha ⟨t, ht⟩ => ?_⟩
  · obtain ⟨a, rfl⟩ := (hatLevelEquiv (ZMod 2) (Equiv.refl _)).surjective a
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ec, ef, ef, ec']
    exact congrArg _ (LinearMap.congr_fun hcomm a)
  · obtain ⟨a, rfl⟩ := (hatLevelEquiv (ZMod 2) (Equiv.refl _)).surjective a
    obtain ⟨t, rfl⟩ := (hatLevelEquiv (ZMod 2) (Equiv.refl _)).surjective t
    rw [ec, LinearEquiv.map_eq_zero_iff] at ha
    rw [ec', ef] at ht
    obtain ⟨s, hs⟩ := hrefl a ha ⟨t, (LinearEquiv.injective _ ht :)⟩
    exact ⟨hatLevelEquiv (ZMod 2) (Equiv.refl _) s, (ec s).trans (congrArg _ hs)⟩

end Bridge

section HatLevel

/-- A chain map that reflects boundaries is injective on homology. -/
private theorem injective_homologyMap_of_reflects {U V : Type*} [AddCommGroup U]
    [Module (ZMod 2) U] [AddCommGroup V] [Module (ZMod 2) V] {dU : U →ₗ[ZMod 2] U}
    {dV : V →ₗ[ZMod 2] V} {φ : U →ₗ[ZMod 2] V} (h : φ ∘ₗ dU = dV ∘ₗ φ)
    (hi : ∀ v, dU v = 0 → φ v ∈ LinearMap.range dV → v ∈ LinearMap.range dU) :
    Injective (homologyMap φ h) :=
  (injective_iff_map_eq_zero _).2 fun a ha => by
    obtain ⟨⟨v, hv⟩, rfl⟩ := homologyMk_surjective _ a
    rw [homologyMap_homologyMk, homologyMk_eq_zero_iff] at ha
    exact homologyMk_eq_zero_iff.2 (hi v hv ha)

open FloerAnalysis.FlavourLevels

variable {G G' : Type*} [Finite G] [Finite G'] {c : G → G → ℤ → ZMod 2}
  {c' : G' → G' → ℤ → ZMod 2} {f : G → G' → ℤ → ZMod 2} {g : G' → G → ℤ → ZMod 2}

/-- **Bijective from both directions.**  Chain maps both ways that reflect boundaries are
bijective on hat homology: the ranks are equal. -/
theorem isHatBijective_of_injective
    (hf : levelMap f Flavour.hat.levels ∘ₗ levelMap c Flavour.hat.levels =
      levelMap c' Flavour.hat.levels ∘ₗ levelMap f Flavour.hat.levels)
    (hg : levelMap g Flavour.hat.levels ∘ₗ levelMap c' Flavour.hat.levels =
      levelMap c Flavour.hat.levels ∘ₗ levelMap g Flavour.hat.levels)
    (inj : ∀ v, levelMap c Flavour.hat.levels v = 0 →
      levelMap f Flavour.hat.levels v ∈ LinearMap.range (levelMap c' Flavour.hat.levels) →
        v ∈ LinearMap.range (levelMap c Flavour.hat.levels))
    (inj' : ∀ w, levelMap c' Flavour.hat.levels w = 0 →
      levelMap g Flavour.hat.levels w ∈ LinearMap.range (levelMap c Flavour.hat.levels) →
        w ∈ LinearMap.range (levelMap c' Flavour.hat.levels)) :
    IsHatBijective c c' f := by
  refine ⟨inj, fun w hw => ?_⟩
  have : Finite Flavour.hat.levels := (Set.finite_singleton (0 : ℤ)).to_subtype
  have := finite_differentialHomology (levelMap c Flavour.hat.levels)
  have := finite_differentialHomology (levelMap c' Flavour.hat.levels)
  have hi := injective_homologyMap_of_reflects hf inj
  have hs : Surjective (homologyMap _ hf) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm (LinearMap.finrank_le_finrank_of_injective hi)
        (LinearMap.finrank_le_finrank_of_injective
          (injective_homologyMap_of_reflects hg inj')))).1 hi
  obtain ⟨a, ha⟩ := hs (homologyMk _ ⟨w, hw⟩)
  obtain ⟨⟨v, hv⟩, rfl⟩ := homologyMk_surjective _ a
  rw [homologyMap_homologyMk, homologyMk_eq_iff] at ha
  exact ⟨v, hv, ha⟩

end HatLevel

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
