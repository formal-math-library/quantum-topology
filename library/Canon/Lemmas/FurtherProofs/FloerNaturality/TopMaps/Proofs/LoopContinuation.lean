/-
The actions of loops commute with continuation maps.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.LoopActions
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.LoopStrips

/-!
# Loops and continuation maps

The action of a loop on the Floer complex of two families of circles is natural for changes of the
path of almost complex structures: it commutes up to homotopy with continuation maps.  The homotopy
weighs the strips of index zero by the sum of their multiplicities at the points of the loop.

## Main results

* `FurtherProofs.FloerNaturality.IsDiscSetting.comp_loopMap`: the square.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (HasFlavour discs)
open FurtherTheory.RibbonMaps (loopDiscs)
open FloerAnalysis.FlavourLevels (restrictCoeff convolve)
open scoped Manifold ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Strips

variable {D : PointedDiagram} {A : AnalyticData D} {S : Set D.Generator} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  {ι : Type*} [Fintype ι]

/-- The discs of index one between generators in `S`, weighted by the sum of their multiplicities at
finitely many points. -/
abbrev setLoops (m : Fin D.k) (q : ι → D.Surface)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (S : Set D.Generator) (x y : S) : ℤ → ZMod 2 :=
  loopDiscs D.lower D.upper (D.w m) q J x.1 y.1

/-- The strips of index zero from generators in `S`, weighted by the sum of their multiplicities. -/
abbrev loopStrips (m : Fin D.k) (q : ι → D.Surface)
    (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (S : Set D.Generator) (x y : S) : ℤ → ZMod 2 :=
  loopPoints (fun x y φ => {u ∈ familyPoints K x y φ | x ∈ S}) (D.w m) q x.1 y.1

variable (H : IsLowRegularJoining A p S K J₀ J₁ T) (hk : D.k = 1) (m : Fin D.k) (hp : 2 < p)
  (hp' : p ≠ ⊤) (hS : FlavourLevels.IsClassClosed D S) {f : Flavour} (q : ι → D.Surface)

include H hk hp hp' hS

/-- The weighted strips of a joining act in the flavour. -/
theorem hasFlavour_loopStrips (hanti : (-1 : ℤ) ∈ f.levels →
    FlavourLevels.HasStrongDomainAntichain D S) : HasFlavour f (loopStrips m q K S) where
  neg x y n hn := Finset.sum_eq_zero fun c _ => by
    have : IsEmpty {t : Point (fun x y φ => {u ∈ familyPoints K x y φ | x ∈ S}) x.1 y.1 //
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1 n} := ⟨fun t =>
      absurd (nonneg_familyPoints A H.isPath ⟨_, t.1.2.2.1⟩ (D.w_notMem m) t.2) (not_le.2 hn)⟩
    exact finsum_of_isEmpty _
  finite hm x y := by
    obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
    have hoff := A.mem_offCurves_of_range_eq hw
    have : Finite {t : Point (familyPoints K) x.1 y.1 // True} :=
      DiscLevels.finite_of_exponent_antichain (T := Point (familyPoints K) x.1 y.1)
        (fun t => exponent D.lower D.upper w t.1.1)
        (H.finite_points hp hp' hk (fun a ha b h => (hS a b h).1 ha) hw x.2 y.1) (fun _ => True)
        fun t t' _ _ => A.exponent_eq_of_le_of_strong hw (hanti hm) x.2 y.2 t.1.2 t'.1.2
          (fun i r hr => nonneg_familyPoints A H.isPath ⟨_, t.2.2⟩ (hoff i) hr)
          (fun i r hr => nonneg_familyPoints A H.isPath ⟨_, t'.2.2⟩ (hoff i) hr)
    have : Finite (Point (familyPoints K) x.1 y.1) :=
      Finite.of_equiv _ (Equiv.subtypeUnivEquiv fun _ => trivial)
    refine (DiscLevels.finite_setOf_exists_isClassMultiplicity
      (fun t : Point (familyPoints K) x.1 y.1 => t.1.1) (D.w_notMem m)).subset fun n hn => ?_
    by_contra hc
    have : IsEmpty {t : Point (fun x y φ => {u ∈ familyPoints K x y φ | x ∈ S}) x.1 y.1 //
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1 n} :=
      ⟨fun t => hc ⟨⟨t.1.1, t.1.2.1, t.1.2.2.1⟩, t.2⟩⟩
    exact hn (Finset.sum_eq_zero fun c _ => finsum_of_isEmpty _)

/-- **The weighted strips of a joining** are a homotopy: the strips commute with the weighted discs
of the two paths. -/
theorem areHomotopicCoefficients_setLoops (hanti : FlavourLevels.HasDomainAntichain D S)
    (hstrong : (-1 : ℤ) ∈ f.levels → FlavourLevels.HasStrongDomainAntichain D S)
    (hq : ∀ c, q c ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) :
    AreHomotopicCoefficients f (FlavourLevels.setCount D m J₀ S) (FlavourLevels.setCount D m J₁ S)
      (convolve (setLoops m q J₀ S) (stripCount D m (fun s t => K t s) S))
      (convolve (stripCount D m (fun s t => K t s) S) (setLoops m q J₁ S)) := by
  have := D.finite_generator
  refine ⟨loopStrips m q K S, hasFlavour_loopStrips H hk m hp hp' hS q hstrong, fun x y n => ?_⟩
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  have hclosed : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ S :=
    fun a ha b h => (hS a b h).1 ha
  have hnn : ∀ {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      A.IsPath J → ∀ (x y : D.Generator) (φ : Cls D.lower D.upper x y),
        (Orbits D.lower D.upper J φ).Nonempty → ∀ n,
          IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n → 0 ≤ n := by
    rintro J hJ x y φ ⟨-, u, hu, rfl⟩ n hn
    exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu (D.w_notMem m) hn
  have key := convolve_loopPoints (H.mapInputs hk m hp hp' hS hanti) (D.w_notMem m)
    (fun a b ha h => hclosed a ha b h)
    (fun a ha b hb r => H.bot.finite_levelDisc hp hp' H.isPath_bot hk hclosed hw hanti m ha hb r)
    (fun a ha b hb r => H.top.finite_levelDisc hp hp' H.isPath_top hk hclosed hw hanti m ha hb r)
    (hnn H.isPath_bot) (hnn H.isPath_top) D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hq
    x y n
  have hs : (fun u v : S => DiscLevels.pointCount
      (fun x y φ => {u ∈ familyPoints K x y φ | x ∈ S}) (D.w m) u.1 v.1) =
      stripCount D m (fun s t => K t s) S := funext fun u => funext fun v => funext fun n => by
    refine Eq.trans (congrArg Nat.cast (Nat.card_congr ?_))
      (continuationCount_eq_pointCount m K u.1 v.1 n).symm
    exact (Equiv.sigmaCongrRight fun _ => Equiv.subtypeEquivRight fun _ =>
      and_iff_left u.2).subtypeEquiv fun _ => Iff.rfl
  rw [hs] at key
  exact (by decide : ∀ r s t u : ZMod 2, r + s = t + u → r + u + s + t = 0) _ _ _ _ key

end Strips

variable {N : ℕ} {D : MultiDiagram N} {a b : Fin N} {ι : Type*} [Fintype ι]
  {Δ : MultiAnalyticData D} {m : Fin D.k} {f : Flavour} [Fact (1 ≤ (3 : ℝ≥0∞))] {hab : a ≠ b}
  {S : Set (D.Generator a b)} {P P' : D.PathOn} {q : ι → D.Surface}

/-- **The action of a loop is natural** for continuation maps. -/
theorem IsDiscSetting.comp_loopMap (h : IsDiscSetting (D.pair a b hab) f S) (hk : D.k = 1)
    (hP : Δ.IsRegularPath 3 a b hab P) (hP' : Δ.IsRegularPath 3 a b hab P')
    (hq : ∀ c, q c ∉ ⋃ e, familySet D.curve e) {A : ℝ → D.PathOn} {T : ℝ}
    (hA : IsLowRegularJoining (Δ.pairData a b hab) 3 S A P P' T) :
    AreHomotopicAt m P P' (loopMap m f S q P' ∘ₗ joiningMap m f S A)
      (joiningMap m f S A ∘ₗ loopMap m f S q P) := by
  refine areHomotopicAt_loopMap hq h h hk hP hP' (h.hasFlavour_strips (m := m) (by norm_num)
    ENNReal.ofNat_ne_top hk hA) (h.isEquivariantChainMap_joiningMap hk hA).1 ?_
  rw [← FlavourLevels.convolve_restrictCoeff (h.respectsBlock_loopDiscs (m := m) (q := q)),
    ← TwoHandle.convolve_restrictCoeff_right (h.respectsBlock_loopDiscs (m := m) (q := q))]
  exact areHomotopicCoefficients_setLoops (D := D.pair a b hab) hA hk m (by norm_num)
    ENNReal.ofNat_ne_top h.closed q h.antichain h.strong
    fun c => FloerTheory.mem_offCurves_of_notMem (D.notMem_circle (hq c) a) (D.notMem_circle (hq c) b)

end FurtherProofs.FloerNaturality
