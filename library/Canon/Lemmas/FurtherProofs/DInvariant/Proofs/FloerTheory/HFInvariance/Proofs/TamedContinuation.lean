import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.StrongContinuation
import Canon.Lemmas.FloerAnalysis.Flavours.TriangularMaps
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Degeneration.Proofs.SignedPath
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Proofs.TamedBridge

/-!
# Continuation over the integers on pointed diagrams

On a pointed diagram with one basepoint and a set of generators closed under classes, the signed
solutions of continuation give isomorphic homology over the integers at any two regular paths: of
every flavour where the set has a strong domain antichain, of hat and `+` where it has a domain
antichain (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Theorem 4.1, p.52).  As one system for all tamed paths serves every choice of
data and two choices share a regular path, the data do not matter either.

## Main definitions

* `HeegaardFloer.AdmitsFlavour D S f`: the antichain that the flavour asks for.

## Main results

* `FurtherProofs.DInvariant.HeegaardFloer.exists_tamedContinuation`: the signed continuation map.
* `FurtherProofs.DInvariant.HeegaardFloer.nonempty_tamedHomology_equiv_of_paths`: two paths of one
  data.
* `FurtherProofs.DInvariant.HeegaardFloer.nonempty_tamedHomology_equiv`: any data. -/

open scoped Manifold ContDiff Polynomial ENNReal

open Set FloerAnalysis FloerAnalysis.Degeneration FloerAnalysis.Continuation
  FloerAnalysis.Orientation

noncomputable section

namespace FurtherProofs.DInvariant.HeegaardFloer

open _root_.HeegaardFloer

open FurtherProofs.DInvariant

/-- A set of generators has a strong domain antichain, or a domain antichain when the levels of
the flavour are bounded below. -/
def AdmitsFlavour (D : PointedDiagram) (S : Set D.Generator) (f : Flavour) : Prop :=
  FlavourLevels.HasStrongDomainAntichain D S ∨
    FlavourLevels.HasDomainAntichain D S ∧ BddBelow f.levels

variable {D : PointedDiagram} {S : Set D.Generator} {f : Flavour}

/-- Either antichain is a domain antichain. -/
theorem AdmitsFlavour.hasDomainAntichain (h : AdmitsFlavour D S f) :
    FlavourLevels.HasDomainAntichain D S :=
  h.elim (fun h => h.hasDomainAntichain) fun h => h.1

/-- A scaled path of data is tamed. -/
theorem isTamedPath_scaledPath (A : AnalyticData D)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (Scaling.scaledPath (fun _ _ => c) J) := by
  obtain ⟨J₀, ⟨-, -, -, hdiag, -, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  exact FarFloer.Signs.isTamedPath_of_isPath (A := A)
    (Scaling.isNearlySymmetricPathFor_scaledPath hdiag hg hJ contMDiffOn_const fun _ _ _ => hc)

variable (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (hk : D.k = 1)
  (m : Fin D.k) {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ₀ : A.IsPath J₀) (hr₀ : D.IsMinusRegular p J₀)
  (hJ₁ : A.IsPath J₁) (hr₁ : D.IsMinusRegular p J₁)

include A hp hp' hk hJ₀ hr₀ hJ₁ hr₁ in
/-- **The signed continuation map.**  For every system for tamed paths the signed solutions of a
generic family give coefficients that commute with the counts of two regular paths, with units on
the diagonal at multiplicity zero and otherwise lowering a weight there; with a strong antichain
they have finite support and lower a weight in every multiplicity. -/
theorem exists_tamedContinuation (õ : TamedOrientations D)
    (hS : FlavourLevels.IsClassClosed D S) (hanti : FlavourLevels.HasDomainAntichain D S) :
    ∃ (F : S → S → ℤ → ℤ),
      (∀ a b n, n < 0 → F a b n = 0) ∧
      FlavourLevels.convolve F (tamedCount õ m J₁ S) =
        FlavourLevels.convolve (tamedCount õ m J₀ S) F ∧
      (∀ x, IsUnit (F x x 0)) ∧
      (∃ wt : S → Set S, ∀ x y, F x y 0 ≠ 0 → y = x ∨ wt y < wt x) ∧
      (FlavourLevels.HasStrongDomainAntichain D S → FlavourLevels.HasFiniteSupport F ∧
        ∃ wt : S → Set S, ∀ x y n, F x y n ≠ 0 → (y = x ∧ n = 0) ∨ wt y < wt x) := by
  classical
  obtain ⟨K, hjoin, hK, hreg⟩ := Continuation.exists_genericFamily A hp hp' hJ₀ hJ₁
  obtain ⟨F₀, hF₀⟩ := exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    D.contMDiff_lower D.contMDiff_upper
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  have hI := isTamedPath_complexPath D
  have hJS := FarFloer.Signs.Degeneration.isStraightJoining_of_family A hjoin hK
  have hN := A.mapInputs hp hp' hk m hJ₀ hr₀ hJ₁ hr₁ hjoin hK hreg hanti
  have := D.finite_generator
  have : Finite S := Subtype.finite
  let ε : ∀ x y : D.Generator, Point (familyPoints K) x y → ℤ :=
    fun x y t => FarFloer.Signs.memberSign (a := x) (b := y) õ K t.1.1 t.2.1
  let F : S → S → ℤ → ℤ :=
    fun a b => DiscLevels.weightCount (fun _ _ t : _ => t.1.1) ε (D.w m) a.1 b.1
  have hnn : ∀ {J}, A.IsPath J → ∀ (x y : D.Generator) (t : Disc D.lower D.upper J x y) n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1 n → 0 ≤ n := by
    rintro J hJ x y ⟨_, _, u, hu, rfl⟩ n hn
    exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu (D.w_notMem m) hn
  have hnnN : ∀ x y (t : Point (familyPoints K) x y) n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1 n → 0 ≤ n :=
    fun x y t => hN.nonneg x y _ ⟨_, t.2.2⟩
  have hfin : ∀ {J}, A.IsPath J → D.IsMinusRegular p J → ∀ x ∈ S, ∀ y ∈ S, ∀ n,
      Finite (DiscLevels.LevelDisc D.lower D.upper (D.w m) J x y n) :=
    fun hJ hr x hx y hy n => A.finite_levelDisc hp hp' hJ hr hk m hw hanti hx hy n
  have hclosed : ∀ x y : D.Generator, x ∈ S → Nonempty (Cls D.lower D.upper x y) → y ∈ S :=
    fun x y hx hc => (hS x y hc).1 hx
  have hcomm : FlavourLevels.convolve F (tamedCount õ m J₁ S) =
      FlavourLevels.convolve (tamedCount õ m J₀ S) F := by
    refine funext fun x => funext fun v => funext fun n => (DiscLevels.convolve_weightCount_comm
      (wA := fun a b (t : Disc D.lower D.upper J₀ a b) =>
        õ.diskSign (x := a) (y := b) J₀ t.1.1 t.2.1)
      (wB := ε) (wA' := ε)
      (wB' := fun a b (t : Disc D.lower D.upper J₁ a b) =>
        õ.diskSign (x := a) (y := b) J₁ t.1.1 t.2.1) (D.w_notMem m)
      (hnn hJ₀) hnnN hclosed (hfin hJ₀ hr₀) hN.finite hnnN (hnn hJ₁) hN.finite (hfin hJ₁ hr₁)
      fun χ _ => ?_).symm
    by_cases hχ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 1
    · exact FarFloer.Signs.finsum_diskSign_memberSign_eq hk A hp hp' hI hF₀ hJS hJ₀ hr₀
        (FarFloer.Signs.isTamedPath_of_isPath hJ₀) (fun c hc => isTamedPath_scaledPath A hJ₀ hc)
        hJ₁ hr₁ (FarFloer.Signs.isTamedPath_of_isPath hJ₁)
        (fun c hc => isTamedPath_scaledPath A hJ₁ hc) hjoin hK hreg hχ
    · have hsum : ∀ {y : D.Generator} (φ : Cls D.lower D.upper x.1 y)
          (ψ : Cls D.lower D.upper y v.1) (i j : ℤ), i + j = 1 →
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ i →
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ j → juxtapose φ ψ ≠ χ := by
        rintro y φ ψ i j hij hi hj rfl
        exact hχ ((isMaslovIndex_juxtapose D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
          x.1.2 y.2 v.1.2 hi hj 1).2 hij.symm)
      have h₀ : IsEmpty {t : Σ y, Disc D.lower D.upper J₀ x.1 y × Point (familyPoints K) y v.1 //
          juxtapose t.2.1.1.1 t.2.2.1.1 = χ} :=
        ⟨fun t => hsum t.1.2.1.1.1 t.1.2.2.1.1 1 0 rfl t.1.2.1.1.2 t.1.2.2.1.2 t.2⟩
      have h₁ : IsEmpty {t : Σ y, Point (familyPoints K) x.1 y × Disc D.lower D.upper J₁ y v.1 //
          juxtapose t.2.1.1.1 t.2.2.1.1 = χ} :=
        ⟨fun t => hsum t.1.2.1.1.1 t.1.2.2.1.1 0 1 rfl t.1.2.1.1.2 t.1.2.2.1.2 t.2⟩
      exact (@finsum_of_isEmpty _ _ _ h₀ _).trans (@finsum_of_isEmpty _ _ _ h₁ _).symm
  have hF : ∀ a b n, n < 0 → F a b n = 0 :=
    fun a b n hn => DiscLevels.weightCount_of_neg hnnN a.1 b.1 hn
  have hdiag : ∀ x : S, IsUnit (F x x 0) := fun x => by
    have hcard := A.natCard_counted_self_zero hp hp' hk m hJ₀ hr₀ hjoin hK hanti x.2
    obtain ⟨hsub, ⟨t⟩⟩ := Nat.card_eq_one_iff_unique.1 hcard
    show IsUnit (DiscLevels.weightCount _ _ _ _ _ _)
    rw [DiscLevels.weightCount, finsum_eq_single _ t fun b hb => absurd (hsub.elim b t) hb]
    exact Int.isUnit_iff.2
      (FarFloer.Signs.memberSign_point_eq_one_or hI hF₀ hJS hjoin hK hp hp' hreg t.1)
  obtain ⟨wt, hwt⟩ := A.exists_weight_lt_of_nonempty hk m hjoin hK ⊥ hanti.eq_zero
  refine ⟨F, hF, hcomm, hdiag, ⟨wt, fun x y hne => (hwt x y 0 (zero_mem _)
    (DiscLevels.nonempty_of_weightCount_ne_zero hne)).imp_left And.left⟩, fun hstrong => ?_⟩
  obtain ⟨wt', hwt'⟩ := A.exists_weight_lt_of_nonempty hk m hjoin hK (S := S) ⊤ hstrong.eq_zero
  refine ⟨⟨hF, fun a b => ?_⟩, wt', fun x y n hne => hwt' x y n (AddSubmonoid.mem_top n)
    (DiscLevels.nonempty_of_weightCount_ne_zero hne)⟩
  have := A.finite_point_of_strong hp hp' hk hstrong hJ₀ hr₀ hJ₁ hr₁ hjoin hK hreg a.2 b.2
  exact (DiscLevels.finite_setOf_exists_isClassMultiplicity
    (fun t : Point (familyPoints K) a.1 b.1 => t.1.1) (D.w_notMem m)).subset fun n hn =>
      (DiscLevels.nonempty_of_weightCount_ne_zero hn).elim fun t => ⟨t.1, t.2⟩

include A hp hp' hk hJ₀ hr₀ hJ₁ hr₁ in
/-- **Two regular paths of one choice of data have isomorphic homology over the integers**, for
every system for tamed paths. -/
theorem nonempty_tamedHomology_equiv_of_paths (õ : TamedOrientations D)
    (hS : FlavourLevels.IsClassClosed D S) (hf : AdmitsFlavour D S f) :
    Nonempty (levelHomology (tamedCount õ m J₀ S) f.levels ≃ₗ[ℤ[X]]
      levelHomology (tamedCount õ m J₁ S) f.levels) := by
  have := D.finite_generator
  have : Finite S := Subtype.finite
  obtain ⟨F, hF, hcomm, hdiag, ⟨wt, hwt⟩, hstr⟩ := exists_tamedContinuation A hp hp' hk m hJ₀ hr₀
    hJ₁ hr₁ õ hS hf.hasDomainAntichain
  have hc : ∀ {J}, A.IsPath J → ∀ a b n, n < 0 → tamedCount õ m J S a b n = 0 :=
    fun hJ a b n hn => DiscLevels.weightCount_of_neg (fun x y t n hn => by
      obtain ⟨u, hu, -⟩ := t.2.2
      exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu (D.w_notMem m) hn)
      a.1 b.1 hn
  rcases hf with hstrong | ⟨-, hbdd⟩
  · obtain ⟨hFs, wt', hwt'⟩ := hstr hstrong
    have hs : ∀ {J}, A.IsPath J → D.IsMinusRegular p J →
        FlavourLevels.HasFiniteSupport (tamedCount õ m J S) := fun {J} hJ hr =>
      ⟨hc hJ, fun a b =>
        have := A.finite_disc_of_strong hp hp' hk hstrong hJ hr a.2 b.2
        (DiscLevels.finite_setOf_exists_isClassMultiplicity
          (fun t : Disc D.lower D.upper J a.1 b.1 => t.1.1) (D.w_notMem m)).subset fun n hn =>
            (DiscLevels.nonempty_of_weightCount_ne_zero hn).elim fun t => ⟨t.1, t.2⟩⟩
    exact FlavourLevels.nonempty_linearEquiv_of_triangular (hs hJ₀ hr₀) (hs hJ₁ hr₁) hFs hcomm
      (e := Equiv.refl _) (E := wt') ⟨hdiag, hwt'⟩ f
  · exact FlavourLevels.nonempty_linearEquiv_of_triangular_zero (e := Equiv.refl _) (E := wt)
      (hc hJ₀) (hc hJ₁) hF hcomm hdiag hwt hbdd

include A hp hp' hk hJ₀ hr₀ hr₁ in
omit hJ₁ in
/-- **Independence of data and path.**  Regular paths of any two choices of data have isomorphic
homology for every system for tamed paths. -/
theorem nonempty_tamedHomology_equiv (A' : AnalyticData D) (hJ₁' : A'.IsPath J₁)
    (õ : TamedOrientations D) (hS : FlavourLevels.IsClassClosed D S) (hf : AdmitsFlavour D S f) :
    Nonempty (levelHomology (tamedCount õ m J₀ S) f.levels ≃ₗ[ℤ[X]]
      levelHomology (tamedCount õ m J₁ S) f.levels) :=
  A.rel_of_two_data A' (fun J => D.IsMinusRegular p J)
    (R := fun J J' => Nonempty (levelHomology (tamedCount õ m J S) f.levels ≃ₗ[ℤ[X]]
      levelHomology (tamedCount õ m J' S) f.levels))
    (fun _ _ _ ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩)
    (fun _ _ h h' hr hr' => nonempty_tamedHomology_equiv_of_paths A hp hp' hk m h hr h' hr' õ hS hf)
    (fun _ _ h h' hr hr' =>
      nonempty_tamedHomology_equiv_of_paths A' hp hp' hk m h hr h' hr' õ hS hf)
    (fun B _ => by
      obtain ⟨G, hG, hGd, hGP⟩ := AnalyticData.holdsForGenericPath_isMinusRegular B hp hp'
      exact ⟨G, hG, hGd, fun J hJ => (hGP J hJ).2⟩) hJ₀ hr₀ hJ₁' hr₁

end FurtherProofs.DInvariant.HeegaardFloer
