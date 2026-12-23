import Canon.Lemmas.FloerApplications.Based.HS.SmallTranslateIso
import Canon.Lemmas.FloerApplications.Based.Isotopy.BandDomains
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.SignedTriangles
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Based.Signs.Proofs.UniformSystems

/-!
# Signed hat maps of three families near the complex structure

Let `θ` be a cycle for some system of the middle pair on good paths near the complex structure.
A system of either outer pair then has one of the other, chosen before the paths, such that near
the complex structure the signed counts of rigid triangles through `θ` are
chain maps, with units where there is one triangle.  With one rigid triangle at each of given pairs
of generators these are the maps that translates, fingers and thin slides consume.

## Main definitions

* `FurtherProofs.DInvariant.FarFloer.Based.HasTamedTriangleBase`,
  `FurtherProofs.DInvariant.FarFloer.Based.HasNearCycle`: the inputs at the triple.
* `FurtherProofs.DInvariant.FarFloer.Based.HasGenericHatMap`: the signed maps of a choice of
  systems.

## Main results

* `FurtherProofs.DInvariant.FarFloer.Based.exists_thirdSystem_hatMap`,
  `FurtherProofs.DInvariant.FarFloer.Based.exists_firstSystem_hatMap`.
* `FurtherProofs.DInvariant.FarFloer.Based.HasGenericHatMap.hasNearHatMaps`: the maps with units
  at given pairs.
-/

open Set Function Filter Finsupp HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.HS

open FloerAnalysis.Orientation FarFloer.ContactIndependence

open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Based

open _root_.FarFloer _root_.FarFloer.Based

variable {n : ℕ} {N : Based.MultiDiagram n} (Δ : Based.MultiAnalyticData N) {i j l : Fin n}

variable (i j l) in
/-- Some systems for all tamed paths of the three pairs carry, at any three paths of the data, a
system for triangles over each family of the data with these paths. -/
def HasTamedTriangleBase : Prop :=
  ∃ (Oab : CoherentOrientation
      {J | IsTamedPath (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)) J}
      (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)))
    (Obc : CoherentOrientation
      {J | IsTamedPath (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l)) J}
      (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l)))
    (Oac : CoherentOrientation
      {J | IsTamedPath (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l)) J}
      (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l))),
    ∀ (Jab Jbc Jac : N.PathOn) (T : ℝ) (K : N.FamilyOn),
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac →
      IsTriangleFamily (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
        Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T K →
      ∃ (𝒦 : Set N.FamilyOn) (G : Set (N.Generator i j)),
        K ∈ 𝒦 ∧ Nonempty (TriangleOrientation Oab Obc Oac Jab Jbc Jac 𝒦 G)

variable [Fact ((1 : ℝ≥0∞) ≤ 4)]

/-- In every neighbourhood of the complex structure `θ` is a cycle of the system on a good
path. -/
def HasNearCycle (hjl : j ≠ l) (obc : Systems (Δ.pairData j l hjl)) (θ : N.Generator j l) :
    Prop :=
  ∀ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace N.Surface N.d)),
    ∃ J ∈ O, Δ.IsGoodPath 4 j l hjl J ∧
      hatSigned obc J (single (⟨θ, mem_univ _⟩ : ↥(univ : Set (N.Generator j l))) 1) = 0

variable (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)

/-- Over paths in any two generic sets near the complex structure and generic families some map
commutes with the signed hat counts of the two systems; an entry has a rigid triangle through `θ`,
and one with a single such triangle is a unit. -/
def HasGenericHatMap (oab : Systems (Δ.pairData i j hij)) (oac : Systems (Δ.pairData i l hil))
    (θ : N.Generator j l) : Prop :=
  ∀ Good Good' : N.PathOn → Prop, (Δ.pairData i l hil).HoldsForGenericPath Good →
    (Δ.pairData i j hij).HoldsForGenericPath Good' →
    ∀ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace N.Surface N.d)),
    ∃ J₁ ∈ O, ∃ J₂ ∈ O, ∃ J₃ ∈ O, (Δ.pairData i j hij).IsPath J₁ ∧
      (Δ.pairData j l hjl).IsPath J₂ ∧ (Δ.pairData i l hil).IsPath J₃ ∧
      Good' J₁ ∧ Good J₃ ∧
      ∃ Pr, HoldsForGenericTriangleFamily (range ∘ N.curve i) (range ∘ N.curve j)
          (range ∘ N.curve l) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ Pr ∧
        ∀ K, Pr K →
          ∃ F : (↥(univ : Set (N.Generator i j)) →₀ ℤ) →ₗ[ℤ]
              (↥(univ : Set (N.Generator i l)) →₀ ℤ),
            (∀ x v, F (single x 1) v ≠ 0 → (rigidTriangles (range ∘ N.curve i) (range ∘ N.curve j)
              (range ∘ N.curve l) N.w K x.1.1 θ.1 v.1.1).Nonempty) ∧
            (∀ x v, (rigidTriangles (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
              N.w K x.1.1 θ.1 v.1.1).ncard = 1 → IsUnit (F (single x 1) v)) ∧
            F ∘ₗ hatSigned oab J₁ = hatSigned oac J₃ ∘ₗ F

variable {Δ hij hjl hil}

/-- Systems that carry systems for triangles wherever base systems do give the maps. -/
theorem hasGenericHatMap_of_systems (hends : HasHatSignedEnds)
    (hadm : N.IsAdmissible) {θ : N.Generator j l}
    {oab : Systems (Δ.pairData i j hij)} {obc : Systems (Δ.pairData j l hjl)}
    {oac : Systems (Δ.pairData i l hil)}
    (hsys : ∀ (Jab Jbc Jac : N.PathOn) (T : ℝ) (K : N.FamilyOn),
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac →
      IsTriangleFamily (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
        Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T K →
      ∃ (𝒦 : Set N.FamilyOn) (G : Set (N.Generator i j)),
        K ∈ 𝒦 ∧ Nonempty (TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G))
    (hθ : HasNearCycle Δ hjl obc θ) : HasGenericHatMap Δ hij hjl hil oab oac θ := by
  intro Good Good' hG hG' O hO
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hgood : ∀ {a b : Fin n} (hab : a ≠ b) {P : N.PathOn → Prop},
      (Δ.pairData a b hab).HoldsForGenericPath P →
        ∃ J ∈ O, (Δ.pairData a b hab).IsPath J ∧ P J ∧ Δ.IsGoodPath 4 a b hab J := by
    intro a b hab P hP
    obtain ⟨U, hU, hd, h⟩ := (Δ.pairData a b hab).toNearlySymmetricData.holdsForGenericPath_forall
      (ι := Fin 2) (P := ![P, Δ.IsGoodPath 4 a b hab]) fun k => by
        fin_cases k
        exacts [hP, Δ.holdsForGenericPath_isGoodPath hp hp' hab (hadm.pair hab)]
    obtain ⟨J, hJO, hJ, hJP⟩ := (Δ.pairData a b hab).toNearlySymmetricData
      |>.exists_generic_near_complexStructure (P := fun J => ∀ k, ![P, Δ.IsGoodPath 4 a b hab] k J)
        ⟨U, hU, hd, h⟩ hO
    exact ⟨J, hJO, hJ, hJP 0, hJP 1⟩
  obtain ⟨J₁, hJ₁, p₁, hg₁, q₁⟩ := hgood hij hG'
  obtain ⟨J₃, hJ₃, p₃, hg₃, q₃⟩ := hgood hil hG
  obtain ⟨J₂, hJ₂, q₂, hcyc⟩ := hθ O hO
  refine ⟨J₁, hJ₁, J₂, hJ₂, J₃, hJ₃, p₁, q₂.path, p₃, hg₁, hg₃, ?_⟩
  set J : Fin n → Fin n → N.PathOn := fun a b =>
    if a = i then (if b = j then J₁ else J₃) else J₂
  have e₁ : J i j = J₁ := (if_pos rfl).trans (if_pos rfl)
  have e₂ : J j l = J₂ := if_neg hij.symm
  have e₃ : J i l = J₃ := (if_pos rfl).trans (if_neg hjl.symm)
  refine ⟨Δ.IsRegularFamily 4 J i j l, ?_, fun K hK => ?_⟩
  · have h := holdsForGenericTriangleFamily_isRegularFamily Δ hij hjl hil (J := J) (e₁ ▸ p₁)
      (e₂ ▸ q₂.path) (e₃ ▸ p₃)
    rwa [e₁, e₂, e₃] at h
  · obtain ⟨-, T, -, hT⟩ := id hK
    obtain ⟨𝒦, G, hK𝒦, ⟨o⟩⟩ := hsys _ _ _ T K (e₁ ▸ p₁) (e₂ ▸ q₂.path) (e₃ ▸ p₃) hT
    obtain ⟨hcomm, hunit⟩ := hatTriangleMap_of_regular Δ hij hjl hil hends hadm (e₁ ▸ q₁)
      (e₂ ▸ q₂) (e₃ ▸ q₃) hK o hK𝒦 (θ := θ) (e₂ ▸ hcyc)
    have : Finite (N.Generator i l) := (N.pair i l hil).finite_generator
    exact ⟨hatTriangleMap o K θ, fun x v h => nonempty_rigidTriangles_of_hatTriangleMap_ne_zero h,
      hunit, by rw [← e₁, ← e₃]; exact hcomm⟩

omit [Fact ((1 : ℝ≥0∞) ≤ 4)] in
/-- **Units at given pairs.**  With one rigid triangle at each pair of `R` on some generic family
near the complex structure the maps are the near maps of the two systems. -/
theorem HasGenericHatMap.hasNearHatMaps {oab : Systems (Δ.pairData i j hij)}
    {oac : Systems (Δ.pairData i l hil)} {θ : N.Generator j l}
    (h : HasGenericHatMap Δ hij hjl hil oab oac θ)
    {R : SymmetricProductSpace N.Surface N.d → SymmetricProductSpace N.Surface N.d → Prop}
    (hone : ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace N.Surface N.d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData i j hij).IsPath J₁ →
        (Δ.pairData j l hjl).IsPath J₂ → (Δ.pairData i l hil).IsPath J₃ →
        ∀ P, HoldsForGenericTriangleFamily (range ∘ N.curve i) (range ∘ N.curve j)
            (range ∘ N.curve l) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
          ∃ K, P K ∧ ∀ (x : N.Generator i j) (v : N.Generator i l), R x.1 v.1 →
            (rigidTriangles (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) N.w K
              x.1 θ.1 v.1).ncard = 1) :
    HasNearHatMaps (D := N.pair i l hil) (a := N.curve i) (b := N.curve j) (c := N.curve l)
      (ha := ⟨N.curve_isSmoothEmbedding i, N.curve_disjoint i, fun k => N.w_notMem k i,
        N.component i⟩)
      (hb := ⟨N.curve_isSmoothEmbedding j, N.curve_disjoint j, fun k => N.w_notMem k j,
        N.component j⟩)
      (hc := ⟨N.curve_isSmoothEmbedding l, N.curve_disjoint l, fun k => N.w_notMem k l,
        N.component l⟩)
      (hab := N.transverse i j hij) (hac := N.transverse i l hil)
      (A := Δ.pairData i l hil) (A' := Δ.pairData i j hij) oac oab θ.1 R := by
  intro Good Good' hG hG' Near Near' hN hN'
  obtain ⟨O, hO, hcount⟩ := hone
  obtain ⟨U, hU, hUN⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hN
  obtain ⟨U', hU', hUN'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hN'
  obtain ⟨J₁, ⟨o₁, -, n₁⟩, J₂, ⟨o₂, -, -⟩, J₃, ⟨o₃, n₃, -⟩, p₁, p₂, p₃, g₁, g₃, Pr, hPr, hF⟩ :=
    h Good Good' hG hG' _ (inter_mem hO (inter_mem hU hU'))
  obtain ⟨K, ⟨hK, T, hT⟩, hR⟩ := hcount J₁ o₁ J₂ o₂ J₃ o₃ p₁ p₂ p₃
    (fun K => Pr K ∧ ∃ T, IsTriangleFamily (range ∘ N.curve i) (range ∘ N.curve j)
      (range ∘ N.curve l) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ T K) fun T hT => by
    obtain ⟨hne, S, hS, hd, hSP⟩ := hPr T hT
    exact ⟨hne, S, hS, hd, fun K hK => ⟨hSP K hK, T, K.2⟩⟩
  obtain ⟨F, hFne, hFunit, hcomm⟩ := hF K hK
  refine ⟨J₃, J₁, p₃, p₁, g₃, g₁, hUN ⟨n₃, p₃⟩, hUN' ⟨n₁, p₁⟩, F, fun x v hxv => ?_, hcomm,
    fun x v hxv => hFunit x v (hR x.1 v.1 hxv)⟩
  obtain ⟨u, ψ, hψ, -, hu⟩ := hFne x v hxv
  obtain ⟨f, hf, hfw, hnn, -⟩ :=
    FarFloer.Based.HS.exists_nonneg_domain_of_mem_moduli Δ hT hψ hu
  exact ⟨f, hf, hfw, hnn⟩

variable (hadm : N.IsAdmissible)
  (hends : HasHatSignedEnds) (hbase : HasTamedTriangleBase Δ i j l)
  (hjoined : ∀ y y' : N.Generator j l,
    Nonempty (WhitneyClass (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l))
      (y : SymmetricProductSpace N.Surface N.d) y'))
  {obc : Systems (Δ.pairData j l hjl)} {θ : N.Generator j l} (hθ : HasNearCycle Δ hjl obc θ)

include hadm hends hbase hjoined hθ

/-- **From the first pair.**  Each of its systems has one of the third with the maps. -/
theorem exists_thirdSystem_hatMap
    (hd : 2 ≤ N.d ∨ Signs.HasLoopsIn (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l)))
    (hspan : ∀ m, ∃ e : Fin N.d → ℤ, ∀ u : C(N.Surface, Circle),
      Circle.degree (u.comp ⟨N.curve l m, (N.curve_isSmoothEmbedding l m).isEmbedding.continuous⟩) =
        ∑ c, e c * Circle.degree
          (u.comp ⟨N.curve j c, (N.curve_isSmoothEmbedding j c).isEmbedding.continuous⟩))
    (oab : Systems (Δ.pairData i j hij)) :
    ∃ oac : Systems (Δ.pairData i l hil), HasGenericHatMap Δ hij hjl hil oab oac θ := by
  obtain ⟨Oab, Obc, Oac, hO⟩ := hbase
  have hfam : ∀ m, Based.Isotopy.IsDiagramFamily (N.pair i l hil) (N.curve m) := fun m =>
    ⟨N.curve_isSmoothEmbedding m, N.curve_disjoint m, fun k => N.w_notMem k m, N.component m⟩
  obtain ⟨oab', obc', oac, e₁, e₂, h⟩ := exists_thirdSystem_forall (D := N.pair i l hil)
    (hfam i) (hfam j)
    (hfam l) (N.transverse i j hij) (N.transverse j l hjl) (N.transverse i l hil) hjoined
    (Δ.pairData i j hij) (Δ.pairData j l hjl) (Δ.pairData i l hil) Oab Obc Oac hd hspan oab obc
  -- the changed systems have the same hat counts
  have e₁ : ∀ J, hatSigned oab' J = hatSigned oab J := e₁
  have e₂ : ∀ J, hatSigned obc' J = hatSigned obc J := e₂
  suffices hg : HasGenericHatMap Δ hij hjl hil oab' oac θ from
    ⟨oac, by simpa only [HasGenericHatMap, e₁] using hg⟩
  refine hasGenericHatMap_of_systems (obc := obc') hends hadm
    (fun Jab Jbc Jac T K h₁ h₂ h₃ hK => ?_)
    (by simpa only [HasNearCycle, e₂] using hθ)
  obtain ⟨𝒦, G, hK𝒦, ⟨B⟩⟩ := hO Jab Jbc Jac T K h₁ h₂ h₃ hK
  exact ⟨𝒦, G, hK𝒦, h _ _ _ _ _ B⟩

/-- **From the third pair.**  Each of its systems has one of the first with the maps. -/
theorem exists_firstSystem_hatMap
    (hd : 2 ≤ N.d ∨ Signs.HasLoopsIn (torus (range ∘ N.curve l)) (torus (range ∘ N.curve j)))
    (hspan : ∀ m, ∃ e : Fin N.d → ℤ, ∀ u : C(N.Surface, Circle),
      Circle.degree (u.comp ⟨N.curve j m, (N.curve_isSmoothEmbedding j m).isEmbedding.continuous⟩) =
        ∑ c, e c * Circle.degree
          (u.comp ⟨N.curve l c, (N.curve_isSmoothEmbedding l c).isEmbedding.continuous⟩))
    (oac : Systems (Δ.pairData i l hil)) :
    ∃ oab : Systems (Δ.pairData i j hij), HasGenericHatMap Δ hij hjl hil oab oac θ := by
  obtain ⟨Oab, Obc, Oac, hO⟩ := hbase
  have hfam : ∀ m, Based.Isotopy.IsDiagramFamily (N.pair i l hil) (N.curve m) := fun m =>
    ⟨N.curve_isSmoothEmbedding m, N.curve_disjoint m, fun k => N.w_notMem k m, N.component m⟩
  obtain ⟨oac', obc', oab, e₁, e₂, h⟩ := exists_firstSystem_forall (D := N.pair i l hil)
    (hfam i) (hfam j)
    (hfam l) (N.transverse i j hij) (N.transverse j l hjl) (N.transverse i l hil) hjoined
    (Δ.pairData i j hij) (Δ.pairData j l hjl) (Δ.pairData i l hil) Oab Obc Oac hd hspan oac obc
  -- the changed systems have the same hat counts
  have e₁ : ∀ J, hatSigned oac' J = hatSigned oac J := e₁
  have e₂ : ∀ J, hatSigned obc' J = hatSigned obc J := e₂
  suffices hg : HasGenericHatMap Δ hij hjl hil oab oac' θ from
    ⟨oab, by simpa only [HasGenericHatMap, e₁] using hg⟩
  refine hasGenericHatMap_of_systems (obc := obc') hends hadm
    (fun Jab Jbc Jac T K h₁ h₂ h₃ hK => ?_)
    (by simpa only [HasNearCycle, e₂] using hθ)
  obtain ⟨𝒦, G, hK𝒦, ⟨B⟩⟩ := hO Jab Jbc Jac T K h₁ h₂ h₃ hK
  exact ⟨𝒦, G, hK𝒦, h _ _ _ _ _ B⟩

end FurtherProofs.DInvariant.FarFloer.Based

end
