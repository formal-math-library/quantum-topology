/-
Lemmas only: triples with a homogeneous image, for circles in another order.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.ReorderedMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.CircleSets
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.RelatedImages

/-!
# Homogeneous images and the order of the circles

Whether the triangle maps of three families have a homogeneous image depends on the circles alone,
not on their order and their parametrisations.

## Main results

* `FurtherProofs.OpenBook.HasHomogeneousTriple.of_range_eq`: the statement above.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality FurtherProofs.ContactClass FloerTheory.BorderedUniqueness
open FurtherTheory.FloerNaturality.Associativity (discs)
open FloerAnalysis.FlavourLevels (IsClassClosed restrictCoeff)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.OpenBook

open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
private def levelShift (R G : Type*) [CommRing R] (e : ℤ) (L L' : Set ℤ) :
    (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

/-- Relabelling and the inclusion of the hat chains. -/
theorem levelShift_relabel {R G G' : Type*} [CommRing R] (e : G ≃ G') {L L' : Set ℤ} (k : ℤ)
    (v : G × L →₀ R) : levelShift R G' k L L' (relabel R L e v) =
      relabel R L' e (levelShift R G k L L' v) := by
  refine LinearMap.congr_fun (f := levelShift R G' k L L' ∘ₗ relabel R L e)
    (g := relabel R L' e ∘ₗ levelShift R G k L L') ?_ v
  refine Finsupp.lhom_ext fun ⟨x, i⟩ r => ?_
  simp only [LinearMap.comp_apply, levelShift, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, Finsupp.linearCombination_single, map_smul, Prod.map_apply, id_eq]
  split_ifs <;> simp

section Relabelled

variable {N N' : ℕ} {D : MultiDiagram N} {M : MultiDiagram N'} {m : Fin D.k} {m' : Fin M.k}
  {i j : Fin N} {i' j' : Fin N'} {hij : i ≠ j} {hij' : i' ≠ j'} {S : Set (D.Generator i j)}
  {S' : Set (M.Generator i' j')} (e : S ≃ S')
  (hd : ∀ x y d, (D.pair i j hij).HasDegreeDifference x.1 y.1 d →
    (M.pair i' j' hij').HasDegreeDifference (e x).1 (e y).1 d)

include hd

/-- Relabelled homogeneous chains. -/
theorem IsHomogeneousChain.relabel {n : ℕ} {v : S × Flavour.hat.levels →₀ ZMod 2}
    (hv : IsHomogeneousChain (D.pair i j hij) n v) :
    IsHomogeneousChain (M.pair i' j' hij') n (relabel (ZMod 2) _ e v) := by
  classical
  intro p' hp' q' hq'
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hp')
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hq')
  exact (hv p hp q hq).imp fun k hk => hd _ _ _ hk

/-- **Relabelled cycles** that generate the plus homology. -/
theorem IsPlusCycle.relabel {P : D.PathOn} {P' : M.PathOn}
    (hc : ∀ x y n, discs m' P' (e x).1 (e y).1 n = discs m P x.1 y.1 n)
    {x : S × Flavour.hat.levels →₀ ZMod 2} (hx : IsPlusCycle hij m S P x) :
    IsPlusCycle hij' m' S' P' (relabel (ZMod 2) _ e x) := by
  have h := fun f : Flavour => isEquivariantChainMap_relabel (L := f.levels) e
    (a := restrictCoeff (discs m P) S S) (b := restrictCoeff (discs m' P') S' S') hc
  refine ⟨?_, hx.homogeneous.relabel e hd, fun u hu => ?_⟩
  · exact (LinearMap.congr_fun (h .hat).2 x).symm.trans
      ((congrArg (FloerNaturality.relabel (ZMod 2) _ e) hx.cycle).trans (map_zero _))
  · obtain ⟨u, rfl⟩ := (bijective_relabel e).2 u
    have hu' : pathDifferential m .plus S P u = 0 := (bijective_relabel e).1
      ((LinearMap.congr_fun (h .plus).2 u).trans (hu.trans (map_zero _).symm))
    rcases hx.generates u hu' with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact .inl ⟨_, (LinearMap.congr_fun (h .plus).2 w).symm.trans
        (congrArg (FloerNaturality.relabel (ZMod 2) _ e) hw)⟩
    · refine .inr ⟨_, (LinearMap.congr_fun (h .plus).2 w).symm.trans
        ((congrArg (FloerNaturality.relabel (ZMod 2) _ e) hw).trans ?_)⟩
      rw [map_sub]
      exact congrArg _ (levelShift_relabel e 0 x).symm

end Relabelled

/-- Differences of degrees for circles in another order. -/
theorem hasDegreeDifference_of_perm {N N₁ : ℕ} {M : MultiDiagram N₁} {a b : Fin N₁} {hab : a ≠ b}
    {c : Fin N → Fin M.d → Circle → M.Surface} (h : AreFamilies (M.pair a b hab) c)
    {ι : Fin N → Fin N₁} {π : Fin N → Equiv.Perm (Fin M.d)}
    (hπ : ∀ i k, range (c i k) = range (M.curve (ι i) (π i k))) {i j : Fin N} {hij : i ≠ j}
    {hij' : ι i ≠ ι j} {x y : M.Generator (ι i) (ι j)} {d : ℤ}
    (hd : (h.multi.pair i j hij).HasDegreeDifference (h.reorderedPoint hπ i j x)
      (h.reorderedPoint hπ i j y) d) : (M.pair (ι i) (ι j) hij').HasDegreeDifference x y d := by
  obtain ⟨φ, μ, n, hμ, hn, rfl⟩ := hd
  induction φ using Quot.ind with
  | mk u =>
    obtain ⟨u, hu⟩ := u
    have hT : ∀ i, torus (range ∘ c i) = torus (range ∘ M.curve (ι i)) := fun i =>
      torus_eq_of_perm (hπ i)
    have key : ∀ p q : SymmetricProductSpace M.Surface M.d,
        IsWhitneyDisk (torus (range ∘ c i)) (torus (range ∘ c j)) p q u →
          IsWhitneyDisk (torus (range ∘ M.curve (ι i))) (torus (range ∘ M.curve (ι j))) p q u :=
      fun p q h => by rwa [hT, hT] at h
    have hu' := key x.1 y.1 hu
    have hiff := isMaslovIndex_perm_iff (hπ i) (hπ j) rfl rfl hu' hu
    exact ⟨Quot.mk _ ⟨u, hu'⟩, μ, n, (hiff.1 μ).1 hμ, fun m => (hiff.2 _ _).1 (hn m), rfl⟩

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **The order of the circles** does not matter. -/
theorem HasHomogeneousTriple.of_range_eq {E : PointedDiagram} {m : Fin E.k} (hk : E.k = 1)
    {c c' : Fin 3 → Fin E.d → Circle → E.Surface} (h : AreFamilies E c) (h' : AreFamilies E c')
    (hA : h.multi.IsAdmissible) (hr : ∀ i, range (range ∘ c' i) = range (range ∘ c i))
    {T : Set (SymmetricProductSpace E.Surface E.d)}
    (hT : IsClassClosed (h.multi.pair 0 1 (by decide)) (Subtype.val ⁻¹' T)) {n : ℕ}
    (H : HasHomogeneousTriple h.multi m 0 1 2 n (Subtype.val ⁻¹' T)) :
    HasHomogeneousTriple h'.multi m 0 1 2 n (Subtype.val ⁻¹' T) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  obtain ⟨π, hπ⟩ := h'.exists_perm h.isDiagramFamily fun i => (hr i).symm
  have g : AreFamilies (h'.multi.pair 0 1 h01) c := ⟨h.two_le, fun i => ⟨(h.isDiagramFamily i).1,
    (h.isDiagramFamily i).2, (h.isDiagramFamily i).3, (h.isDiagramFamily i).4⟩, h.crosses,
    h.no_triple⟩
  obtain ⟨Δ⟩ := h'.multi.nonempty_multiAnalyticData
  let Δ' := g.reorderedData (ι := id) surjective_id hπ Δ
  obtain ⟨P, hP⟩ := exists_regularPath Δ' h01
  obtain ⟨Q, hQ⟩ := exists_regularPath Δ' h12
  obtain ⟨R, hR⟩ := exists_regularPath Δ' h02
  obtain ⟨_, _, _, Δ₀, P₀, R₀, φ₀, hP₀, hR₀, hφ₀, h₀⟩ := H
  have H := isProductSetting_of_isAdmissible (D := h.multi) hk hA m h01 h12 h02 hT (f := .hat)
    fun h => absurd (show (-1 : ℤ) = 0 from h) (by norm_num)
  obtain ⟨Q₀, θ₀, -, hQ₀, hθ₀, -⟩ := id hφ₀
  obtain ⟨θ, hθ⟩ := exists_isTopGenerator_common (D := h.multi) (Δ' := Δ') hk H.snd hQ₀ hQ ⟨θ₀, hθ₀⟩
  obtain ⟨K, hK⟩ := exists_trianglePaths hP hQ hR
  have hφ := isUpperMap_rightProduct (D := g.multi) (m := m) (f := .hat) (S₁ := Subtype.val ⁻¹' T)
    (S₃ := (univ : Set (g.multi.Generator 0 2))) h01 h12 hK
    (by rwa [trianglePaths_snd _ _ _ h01]) (by rwa [trianglePaths_snd _ _ _ h01])
  rw [trianglePaths_fst _ _ _ h12, trianglePaths_top] at hφ
  obtain ⟨x, v, hx, hv, w, hw⟩ := h₀.of_isUpperMap (D := h.multi) hk hA hT hP₀ hR₀ hP hR hφ₀ hφ
  let e₁ : ↥(Subtype.val ⁻¹' T : Set (g.multi.Generator 0 1)) ≃
      ↥(Subtype.val ⁻¹' T : Set (h'.multi.Generator 0 1)) :=
    (g.reorderedPoint (ι := id) hπ 0 1).symm.subtypeEquiv fun x => Iff.rfl
  let e₃ : ↥(univ : Set (g.multi.Generator 0 2)) ≃ ↥(univ : Set (h'.multi.Generator 0 2)) :=
    (g.reorderedPoint (ι := id) hπ 0 2).symm.subtypeEquiv fun x => Iff.rfl
  obtain ⟨ψ, hψ, hψφ⟩ := g.exists_isUpperMap (ι := id) hπ surjective_id h01 h01 h12 h12 e₃
    (fun v => Equiv.apply_symm_apply _ v.1) e₁ (fun x => Equiv.apply_symm_apply _ x.1) hφ
  have hd : ∀ {i j : Fin 3} (hij : i ≠ j) (x y : g.multi.Generator i j) (d : ℤ),
      (g.multi.pair i j hij).HasDegreeDifference x y d →
        (h'.multi.pair i j hij).HasDegreeDifference ((g.reorderedPoint (ι := id) hπ i j).symm x)
          ((g.reorderedPoint (ι := id) hπ i j).symm y) d := fun hij x y d h =>
    hasDegreeDifference_of_perm g hπ (hij := hij) h
  have hc : ∀ {i j : Fin 3} (P : h'.multi.PathOn) (x y : g.multi.Generator i j) (n : ℤ),
      discs (D := h'.multi) m P ((g.reorderedPoint (ι := id) hπ i j).symm x)
        ((g.reorderedPoint (ι := id) hπ i j).symm y) n = discs (D := g.multi) m P x y n :=
    fun P x y n => (g.discs_reorderedPoint hπ P _ _ n).symm
  have hrel := isEquivariantChainMap_relabel (L := Flavour.hat.levels) e₃
    (a := restrictCoeff (discs (D := g.multi) m R) univ univ)
    (b := restrictCoeff (discs (D := h'.multi) m R) univ univ) fun x y n => hc R x.1 y.1 n
  refine ⟨h01, h12, h02, Δ, P, R, ψ, g.isRegularPath_of_reorderedData hπ surjective_id h01 hP,
    g.isRegularPath_of_reorderedData hπ surjective_id h02 hR, hψ, relabel (ZMod 2) _ e₁ x,
    relabel (ZMod 2) _ e₃ v, hx.relabel e₁ (fun x y d => hd h01 x.1 y.1 d)
      fun x y n => hc P x.1 y.1 n, hv.relabel e₃ (fun x y d => hd h02 x.1 y.1 d),
    relabel (ZMod 2) _ e₃ w, ?_⟩
  exact (LinearMap.congr_fun hrel.2 w).symm.trans ((congrArg (relabel (ZMod 2) _ e₃) hw).trans
    ((map_sub _ _ _).trans (congrArg (· - _) (LinearMap.congr_fun hψφ x).symm)))

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
