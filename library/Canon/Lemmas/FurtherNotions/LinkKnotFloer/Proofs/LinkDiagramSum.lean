/-
Lemmas only: the signed count of the generators of a diagram of a link.
-/
import Canon.Lemmas.KnotFloer.EulerCharacteristic
import Canon.Lemmas.FurtherNotions.KnotFloer.LinkAgreement.Proofs.HolomorphicGroups
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.BigradedDiagram
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.TopOfQuotient

/-!
# The Euler sum of a diagram of a link

On a diagram of a link with one pair of basepoints on every component, the generators have a Maslov
grading and an Alexander multi-grading.  The signed count of the generators by the sum of their
Alexander gradings is the Euler characteristic of the hat homology of a grid diagram of the link.

## Main results

* `FurtherNotions.LinkKnotFloer.holdsForGenericPath_linkEulerSum`: the signed count.
* `FurtherNotions.LinkKnotFloer.hasEulerSum_of_isDiagramOfLink`: the Euler sum of a diagram of the link.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Link Module AddMonoidAlgebra
open _root_.Grid (Diagram)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.LinkKnotFloer

/-- The image of a graded Euler characteristic under a map of the second gradings. -/
theorem mapDomain_gradedEulerChar {k A B : Type*} [Semiring k] {H : ℤ → A → Type*}
    [∀ d s, AddCommMonoid (H d s)] [∀ d s, Module k (H d s)]
    (h : {p : ℤ × A | finrank k (H p.1 p.2) ≠ 0}.Finite) (f : A → B) :
    mapDomain f (gradedEulerChar k H) =
      ∑ᶠ p : ℤ × A,
        ((p.1.negOnePow : ℤ) * (finrank k (H p.1 p.2) : ℤ)) • single (f p.2) (1 : ℤ) := by
  let F : AddMonoidAlgebra ℤ A →+ AddMonoidAlgebra ℤ B :=
    ⟨⟨mapDomain f, mapDomain_zero f⟩, mapDomain_add f⟩
  change F (∑ᶠ p : ℤ × A, single p.2 ((p.1.negOnePow : ℤ) * (finrank k (H p.1 p.2) : ℤ))) = _
  rw [F.map_finsum (h.subset fun p hp h0 => hp (by simp [h0]))]
  refine finsum_congr fun p => ?_
  change mapDomain f (single p.2 _) = _
  rw [mapDomain_single, smul_single, smul_eq_mul, mul_one]

variable {l : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
  {n : ℕ} {G : Diagram n} {start : Fin l → Fin n}
  {g : ℕ} {H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {α β : Fin (g + l - 1) → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {w z : Fin l → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {ι : S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {a b : Fin (g + l - 1) → Circle → S} {w' z' : Fin l → S}
  {B : Set S} {W : Set (SymmetricProductSpace S (g + l - 1))}
  {η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-- **The Euler sum of a diagram of a link.**  On an admissible diagram with one pair of basepoints
on every component, for a generic path, the signed count of the generators by their total Alexander
grading is the graded Euler characteristic of the hat homology of a grid diagram of the link. -/
theorem holdsForGenericPath_linkEulerSum (hl : 1 ≤ l) (hG : G.PresentsAt start L)
    (hL : Manifold3.IsLinkDiagram g l H₁ H₂ α β w z L)
    (hwzL : ∀ i, w i ∈ range (L i) ∧ z i ∈ range (L i))
    (hadm : Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (range w))
    (hcross : ∀ i j s t, α i s = β j t → ∃ ε, Manifold3.IsHeegaardCrossing
      (Manifold.sphereOrientation 3) H₁ H₂ (α i) (β j) s t ε)
    (hc : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) g l H₁ H₂ α β w ι)
    (hab : ∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u)
    (hwz : ∀ i, ι (w' i) = w i ∧ ι (z' i) = z i)
    (hT : ∃ J₀, IsNearlySymmetric (range ∘ a) (range ∘ b) B W η J₀)
    (hB : MeetsEveryRegion (range ∘ a) (range ∘ b) B)
    (hW : Disjoint (closure W) (torus (range ∘ a) ∪ torus (range ∘ b))) (T : Grid.SignAssignment n)
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) (hu : ∀ c, u.1 c ∈ range start) :
    HoldsForGenericPath hT fun J =>
      ∃ (M : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → ℤ)
        (A : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → Fin l → ℚ),
        IsGrading (range ∘ a) (range ∘ b) w' z' J id M A ∧
          IsGreatest (classDegrees (hatFloerDifferential SymmetricProductSpace.mk (range ∘ a)
            (range ∘ b) w' w' J) M) 0 ∧
          mapDomain (Int.cast : ℤ → ℚ) (gradedEulerChar ℤ fun e i : ℤ =>
              _root_.KnotFloer.hatHomology G T u ((e : ℚ) - ((l : ℚ) - 1) / 2) i) =
            (((l : ℤ) - 1).negOnePow : ℤ) •
              ∑ᶠ x, ((M x).negOnePow : ℤ) • single (∑ i, A x i) (1 : ℤ) := by
  obtain ⟨U, hU, hUd, hUP⟩ := KnotFloer.holdsForGenericPath_linearEquiv_gridHomology hl hG hL hwzL
    hadm hcross hc hab hwz hT hB hW
  refine ⟨U, hU, hUd, fun J hJ => ?_⟩
  obtain ⟨M, A, hMA, hY, hz, h⟩ := hUP J hJ
  have : Finite ↥(torus (range ∘ a) ∩ torus (range ∘ b)) := by
    rcases Nat.eq_zero_or_pos (g + l - 1) with h0 | hd
    · obtain ⟨rfl, rfl⟩ : g = 0 ∧ l = 1 := ⟨by omega, by omega⟩
      obtain ⟨hu⟩ := PointModel.nonempty_unique_torus_inter (range ∘ a) (range ∘ b)
      exact @Finite.of_fintype _ hu.fintype
    · exact (LinkPointed.ofComplex hc hd hab (fun i => (hwz i).1) z').D.finite_generator
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ a) ∩
    torus.model SymmetricProductSpace.mk (range ∘ b)) := this
  have htop : IsGreatest (classDegrees (hatFloerDifferential SymmetricProductSpace.mk (range ∘ a)
      (range ∘ b) w' w' J.1) M) 0 :=
    isGreatest_classDegrees_of_minus (fun x y => (HatDifferential.single_apply
      (q := SymmetricProductSpace.mk) (w := w') x y).trans
        (constantCoeff_minusDifferential_apply hMA.1 x y).symm) hY hMA.2.2.1 hMA.2.2.2.1
  refine ⟨M, A, hMA, htop, ?_⟩
  have hcard : Fintype.card G.Component = l := by
    rw [← Fintype.card_fin l]
    exact (Fintype.card_congr (Equiv.ofBijective _ hG.bijective)).symm
  have himage : Finset.univ.image u.1 = Finset.univ.image start := by
    refine Finset.Subset.antisymm (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨i, hi⟩ := hu c
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨j, hj⟩ := hu (G.comp (start i))
      refine Finset.mem_image.2 ⟨_, Finset.mem_univ (G.comp (start i)), ?_⟩
      rw [← hj, hG.bijective.injective (show G.comp (start j) = G.comp (start i) by rw [hj, u.2])]
  have hZ : ∀ c, ∃ z ∈ Finset.univ.image u.1, G.comp z = c := fun c =>
    ⟨u.1 c, Finset.mem_image_of_mem _ (Finset.mem_univ c), u.2 c⟩
  have h2 : Grid.IsSignFunction (ZMod 2) (fun _ : Grid.EmptyRectB n => (1 : ℤˣ)) :=
    Grid.isSignFunction_of_two_eq_zero rfl _
  have hfin : {p : ℤ × (G.Component → ℚ) | finrank (ZMod 2) (G.gridHomology (ZMod 2) (fun _ => 1)
      (Finset.univ.image u.1) p.1 p.2) ≠ 0}.Finite := by
    refine (G.finite_setOf_nontrivial_gridHomology _ h2 _ hZ).subset fun p hp => ?_
    by_contra h
    have := not_nontrivial_iff_subsingleton.1 h
    exact hp Module.finrank_zero_of_subsingleton
  have key := KnotFloer.mapDomain_gradedEulerChar_hatHomology G T u
  rw [hcard, KnotFloer.gradedEulerChar_gridHomology_eq G (T.isSignFunction ℤ) h2
    (Finset.univ.image u.1) hZ] at key
  refine key.trans (congrArg _ ((mapDomain_gradedEulerChar hfin _).trans ?_))
  have heul := finsum_finrank_bigradedHomology
    (hatFloerDifferential_eq_ite_constantCoeff hMA.1 hMA.2.1 hz) hY
    fun s => single (∑ i, s i) (1 : ℤ)
  refine Eq.trans ?_ heul
  let c : Fin l ≃ G.Component := Equiv.ofBijective _ hG.bijective
  rw [← finsum_comp_equiv (Equiv.prodCongr (Equiv.refl ℤ) (c.arrowCongr (Equiv.refl ℚ)).symm)]
  refine finsum_congr fun p => ?_
  refine congrArg₂ (fun (r : ℕ) (v : AddMonoidAlgebra ℤ ℚ) => ((p.1.negOnePow : ℤ) * (r : ℤ)) • v)
    ?_ (congrArg (fun q : ℚ => single q (1 : ℤ)) (c.sum_comp p.2).symm)
  rw [himage]
  exact (h p.1 p.2).some.finrank_eq.symm

/-- A Laurent polynomial whose exponents are those of another one up to a rational constant is a
power of the variable times the other one. -/
theorem exists_eq_T_mul {p q : LaurentPolynomial ℤ} {c : ℚ}
    (h : mapDomain (Int.cast : ℤ → ℚ) p = single c (1 : ℤ) * mapDomain (Int.cast : ℤ → ℚ) q) :
    ∃ k : ℤ, p = LaurentPolynomial.T k * q := by
  have hinj : Function.Injective (mapDomain (R := ℤ) (Int.cast : ℤ → ℚ)) :=
    mapDomain_injective Int.cast_injective
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨0, hinj (by rw [h, mapDomain_zero, mul_zero, mul_zero, mapDomain_zero])⟩
  obtain ⟨a, ha⟩ : ∃ a, q.coeff a ≠ 0 := by
    by_contra! h0
    exact hq (AddMonoidAlgebra.ext (Finsupp.ext h0))
  obtain ⟨b, hb⟩ : c + a ∈ range (Int.cast : ℤ → ℚ) := by
    by_contra hn
    have h1 := congrArg (fun f => f.coeff (c + a)) h
    simp only [coeff_single_mul_add, one_mul] at h1
    exact ha ((Finsupp.mapDomain_apply Int.cast_injective q.coeff a).symm.trans
      (h1.symm.trans (Finsupp.mapDomain_of_notMem_range _ _ hn)))
  refine ⟨b - a, hinj (h.trans ?_)⟩
  rw [show (Int.cast : ℤ → ℚ) = Int.castAddHom ℚ from rfl, mapDomain_mul, LaurentPolynomial.T,
    mapDomain_single]
  simp [hb]

/-- **The Euler sum of a numbered diagram of a link.**  On an admissible numbered diagram of the
link, for a generic path, there are gradings for all pairs of basepoints for which the hat complex
has its top class in degree zero, and the Euler sum is that of a grid diagram up to a power of the
variable and the sign `(-1)^(l - 1)`. -/
theorem holdsForGenericPath_linkPointed {P : LinkPointed l}
    (hP : P.IsDiagramOfLink (Manifold.sphereOrientation 3) L id) (hA : P.D.IsAdmissible)
    (𝒜 : AnalyticData P.D) (hG : G.PresentsAt start L) (T : Grid.SignAssignment n)
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) (hu : ∀ c, u.1 c ∈ range start) :
    𝒜.HoldsForGenericPath fun J =>
      ∃ M A, KnotFloer.IsBigraded P.D (range P.z) M A ∧
        IsGreatest (classDegrees (P.D.hatDifferential J) M) 0 ∧
        ∃ k : ℤ, (gradedEulerChar ℤ fun e i : ℤ =>
            _root_.KnotFloer.hatHomology G T u ((e : ℚ) - ((l : ℚ) - 1) / 2) i) =
          (((l : ℤ) - 1).negOnePow : ℤ) •
            (LaurentPolynomial.T k * IsKnotFilteredComplex.eulerSum M A) := by
  have hvalid := hP.isValid hA
  have hz : Function.Injective P.z := by
    obtain ⟨H₁, H₂, ι, -, hL, -⟩ := hP
    exact (hL.isPointed.2.basepoint_injective).of_comp
  have := P.D.finite_generator
  suffices H : 𝒜.HoldsForGenericPath fun J => ∃ M A, P.IsRelativeGrading id M A ∧
      IsGreatest (classDegrees (P.D.hatDifferential J) M) 0 ∧
      mapDomain (Int.cast : ℤ → ℚ) (gradedEulerChar ℤ fun e i : ℤ =>
          _root_.KnotFloer.hatHomology G T u ((e : ℚ) - ((l : ℚ) - 1) / 2) i) =
        (((l : ℤ) - 1).negOnePow : ℤ) •
          ∑ᶠ x, ((M x).negOnePow : ℤ) • single (∑ i, A x i) (1 : ℤ) by
    obtain ⟨U, hU, hUd, hUP⟩ := H
    refine ⟨U, hU, hUd, fun J hJ => ?_⟩
    obtain ⟨M, A, hMA, htop, hsum⟩ := hUP J hJ
    obtain ⟨A₀, c, hA₀, hc⟩ := exists_isBigraded hvalid hz hMA
    have := Fintype.ofFinite P.D.Generator
    obtain ⟨k, hk⟩ := exists_eq_T_mul (c := c)
      (p := (((l : ℤ) - 1).negOnePow : ℤ) • gradedEulerChar ℤ fun e i : ℤ =>
        _root_.KnotFloer.hatHomology G T u ((e : ℚ) - ((l : ℚ) - 1) / 2) i)
      (q := IsKnotFilteredComplex.eulerSum M A₀) (by
        rw [show (Int.cast : ℤ → ℚ) = Int.castAddHom ℚ from rfl] at hsum ⊢
        simp only [← AddMonoidAlgebra.mapDomainRingHom_apply] at hsum ⊢
        rw [map_zsmul, hsum, smul_smul, Int.units_coe_mul_self, one_smul,
          IsKnotFilteredComplex.eulerSum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
          map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_zsmul, mul_smul_comm, LaurentPolynomial.T, AddMonoidAlgebra.mapDomainRingHom_apply,
          mapDomain_single, single_mul_single, one_mul, hc, add_comm]
        rfl)
    exact ⟨M, A₀, hA₀, htop, k, by rw [← hk, smul_smul, Int.units_coe_mul_self, one_smul]⟩
  obtain ⟨D, w, z, hw, hr⟩ := P
  have hk : D.k = l := LinkPointed.k_eq ⟨D, w, z, hw, hr⟩
  have hd : D.genus + l - 1 = D.d := LinkPointed.genus_add_sub_one ⟨D, w, z, hw, hr⟩
  obtain ⟨g, k, d, _, hpos, S, hS, lower, upper, w₀, _, _, _, _, _, _, _, _, _⟩ := D
  dsimp only at hk hd
  subst hk hd
  obtain ⟨H₁, H₂, ι, hc, hL, hwzL⟩ := hP
  have hab : ∀ i u, ι (lower i u) = (ι ∘ lower i) u ∧ ι (upper i u) = (ι ∘ upper i) u :=
    fun i u => ⟨rfl, rfl⟩
  have hadm := (PointedDiagram.isAdmissible_ofComplex_iff hc hpos hab fun _ => rfl).1 (by
    rw [PointedDiagram.IsAdmissible] at hA ⊢
    exact hr ▸ hA)
  obtain ⟨U, hU, hUd, hUP⟩ := holdsForGenericPath_linkEulerSum hc.isPointed.basepoint_pos hG hL hwzL
    hadm hc.exists_crossing hc hab (fun i => ⟨rfl, rfl⟩) 𝒜.exists_isNearlySymmetric
    𝒜.meetsEveryRegion 𝒜.disjoint_closure T u hu
  refine ⟨U, hU, hUd, fun J hJ => ?_⟩
  obtain ⟨M, A, hMA, htop, hsum⟩ := hUP J hJ
  exact ⟨M, A, ⟨hMA.1, hMA.2.1⟩, (congrArg (fun δ => IsGreatest (classDegrees δ M) 0)
    (hatFloerDifferential_congr_range hr _ _ _)).mp htop, hsum⟩

/-- **The Euler sum of a diagram of a link** is the Euler characteristic of the hat homology of a
grid diagram of the link, up to the sign `(-1)^(l - 1)`. -/
theorem hasEulerSum_of_isDiagramOfLink {P : LinkPointed l}
    (hP : P.IsDiagramOfLink (Manifold.sphereOrientation 3) L id) (hA : P.D.IsAdmissible)
    (hG : G.PresentsAt start L) (T : Grid.SignAssignment n)
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) (hu : ∀ c, u.1 c ∈ range start) :
    HasEulerSum P.D (range P.z) ((((l : ℤ) - 1).negOnePow : ℤ) • gradedEulerChar ℤ fun e i : ℤ =>
      _root_.KnotFloer.hatHomology G T u ((e : ℚ) - ((l : ℚ) - 1) / 2) i) := by
  obtain ⟨𝒜⟩ := BDC.moveInputs.nonempty_data P.D
  obtain ⟨U, hU, hUd, hUP⟩ := holdsForGenericPath_linkPointed hP hA 𝒜 hG T u hu
  refine ⟨𝒜, U, hU, hUd, fun J hJ => ?_⟩
  obtain ⟨M, A, hMA, htop, k, hk⟩ := hUP J hJ
  exact ⟨M, A, hMA, htop, k, by rw [hk, smul_smul, Int.units_coe_mul_self, one_smul]⟩

end FurtherNotions.LinkKnotFloer

end
