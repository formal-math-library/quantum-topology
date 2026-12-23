/-
The maps of a standard curl with one pigment.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.OnePigmentMaps
import Canon.Lemmas.FoamCategories.Reidemeister.CurlMove

/-!
# A standard curl with one pigment

With one pigment the plain cup and cap of a curl have degree zero, and one of them and minus the
other are inverse to one another between the oriented resolutions.  So the lists of pieces of a
standard curl are equivalences wherever it replaces a standard strand.

* `FoamCat.StandardCurl.exists_isHomotopyInverse_of_loop`: the maps, at a loop of either turn.
* `FoamCat.StandardCurl.exists_isHomotopyInverse_one`: the maps at the standard curl.
-/

open GlFoam GlFoam.DrawnDiagram LinkPoly.FoamEvaluation MvPolynomial FloerLinks

namespace FoamCat.StandardCurl

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- With one pigment each list of a curl is one piece without dots. -/
theorem lists_one (T : SymPoly 1 ℤ → ℕ → ℕ → LocalTerm 1) :
    List.ofFn (plainTerms T) = [T 1 0 0] ∧ List.ofFn (dottedTerms T) = [T (-1) 0 0] := by
  have h1 : ∑ i : Fin 1, (1 - (i : ℕ)) = 1 := by simp
  refine ⟨by rw [List.ofFn_succ, List.ofFn_zero]; rfl, ?_⟩
  rw [List.ofFn_congr h1, List.ofFn_succ, List.ofFn_zero]
  refine congrArg (· :: []) ?_
  have key : ∀ q : (i : Fin 1) × Fin (1 - i), (q.1 : ℕ) = 0 ∧ (q.2 : ℕ) = 0 := fun q => by
    have := q.2.2
    omega
  have sym : GlFoam.CurlMaps.rootSym 1 (0 + 1 + 0) = 1 :=
    Subtype.ext (by simp [GlFoam.CurlMaps.rootSym, Vinyl.rootCoeff])
  have H : ∀ a b : ℕ, a = 0 → b = 0 →
      T (-GlFoam.CurlMaps.rootSym 1 (a + 1 + b)) a b = T (-1) 0 0 := by
    rintro a b rfl rfl
    rw [sym]
  exact H _ _ (key _).1 (key _).2

section Loop

variable {E E' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ} {c : Fin E'.numCrossings} {l pos : Bool}

set_option maxHeartbeats 400000 in
-- the resolutions in the disc are large terms to unify
open Classical in
/-- **The pieces at a loop with one pigment**, wherever it replaces a strand: realised by the
maps round the circle, they are inverse equivalences. -/
theorem exists_isHomotopyInverse_of_loop (hA : AgreeOutside E E' U m)
    (hD' : ∀ x, E'.colour x = 1) (S : CurlStraightening E E' c l)
    (hS : ∀ d : Fin E.numCrossings, ((S.crossing d).1 : ℕ) = d)
    (hE : E.numCrossings = m) (hE' : E'.numCrossings = m + 1) (hcm : (c : ℕ) = m)
    (hc : E'.arcEnd (c, !l) = (c, l)) (cup cap : SymPoly 1 ℤ → ℕ → ℕ → LocalTerm 1)
    (ecup : ∀ a, (cup a 0 0).coeff = a ∧ (cup a 0 0).dots = [])
    (ecap : ∀ a, (cap a 0 0).coeff = a ∧ (cap a 0 0).dots = [])
    (fcup : ∀ r R (h : S.Agrees r R 0), ∃ W : FoamBetween (E.resolution r) (E'.resolution R),
      (∀ a, (cup a 0 0).IsRealizedBy U W) ∧
        StateSpace.foamMap 1 ℤ W = S.cupMap 1 hD' h hc 0)
    (fcap : ∀ r R (h : S.Agrees r R 0), ∃ W : FoamBetween (E'.resolution R) (E.resolution r),
      (∀ a, (cap a 0 0).IsRealizedBy U W) ∧
        StateSpace.foamMap 1 ℤ W = S.capMap 1 hD' h hc 0)
    (tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm 1))
    (htf : ∀ a b, tf a b = if b 0 = 0 then
      bif pos then List.ofFn (plainTerms cup) else List.ofFn (dottedTerms cup) else [])
    (htg : ∀ a b, tg a b = if a 0 = 0 then
      bif pos then List.ofFn (dottedTerms cap) else List.ofFn (plainTerms cap) else []) :
    ∃ (F : GradedChainMap 1 E E' 0) (G : GradedChainMap 1 E' E 0),
      IsLocalMapWith U m tf F ∧ IsLocalMapWith U m tg G ∧ F.IsHomotopyInverse G := by
  have agrees : ∀ r R, SameOuter E E' m r R → (∀ i, innerState E' m R i = 0) →
      S.Agrees r R 0 := fun r R ho hi => by
    refine ⟨fun d => (ho d (S.crossing d).1 (hS d).symm (lt_of_lt_of_eq d.2 hE)).symm, ?_⟩
    have := hi 0
    rw [innerState, dif_pos (by omega)] at this
    rwa [show (⟨m + 0, by omega⟩ : Fin E'.numCrossings) = c from Fin.ext hcm.symm] at this
  let c₀ : SymPoly 1 ℤ := bif pos then 1 else -1
  let c₁ : SymPoly 1 ℤ := bif pos then -1 else 1
  have hcoef : c₁ * c₀ = -1 := by cases pos <;> simp [c₀, c₁]
  have hup : ∀ r R (h : S.Agrees r R 0),
      IsPieceSum U [cup c₀ 0 0] (c₀ • S.cupMap 1 hD' h hc 0) := fun r R h => by
    obtain ⟨W, hW, e⟩ := fcup r R h
    have := IsPieceSum.single (fun d hd => absurd hd (by simp [(ecup c₀).2])) (hW c₀)
    rwa [(ecup c₀).1, e] at this
  have hdown : ∀ r R (h : S.Agrees r R 0),
      IsPieceSum U [cap c₁ 0 0] (c₁ • S.capMap 1 hD' h hc 0) := fun r R h => by
    obtain ⟨W, hW, e⟩ := fcap r R h
    have := IsPieceSum.single (fun d hd => absurd hd (by simp [(ecap c₁).2])) (hW c₁)
    rwa [(ecap c₁).1, e] at this
  -- between the oriented resolutions
  have h₀ := agrees (fun _ => 0) (fun _ => 0) (fun _ _ _ _ => rfl) OnePigment.innerState_zero
  have hloop := S.isCycleStep_loop hD' h₀ hc l
  have hflow : ∀ k, (E.resolution fun _ => 0).netFlow (E'.loopCycle c l k)
      (E'.loopCycle c l (k + 1)) = 0 := fun k =>
    S.netFlow_loopCycle hD' h₀ hc k _
  have hne := OnePigment.colourings_nonempty (OnePigment.thickness_resolution_zero hA.2.2.2.1)
  have hdot : (dotPower 0 : MvPolynomial.symmetricSubalgebra (Fin 1) ℤ) = 1 :=
    Subtype.ext (by simp [dotPower])
  obtain ⟨k₀, k₁⟩ := OnePigment.map_symm_comp_map hloop (E.isDualWeb_resolution 1 _)
    (E'.isDualWeb_resolution 1 _) hne (fun k => (hflow k).le) (by
      rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun k _ => ?_)]
      · exact dvd_zero 4
      have := hflow (k - 1)
      rw [sub_add_cancel] at this
      rw [this, hflow k]
      exact fun h => h rfl)
  have hcup : S.cupMap 1 hD' h₀ hc 0 = (hloop.slab 1).map (E.isDualWeb_resolution 1 _)
      (E'.isDualWeb_resolution 1 _) := by
    rw [← hdot]
    rfl
  have hcap : S.capMap 1 hD' h₀ hc 0 = (hloop.symm.slab 1).map (E'.isDualWeb_resolution 1 _)
      (E.isDualWeb_resolution 1 _) := by
    rw [← hdot]
    rfl
  obtain ⟨F, G, hF, hG, hFG⟩ := OnePigment.exists_tangleMaps hA hA.symm
    (L := [cup c₀ 0 0]) (L' := [cap c₁ 0 0])
    (φ := c₀ • S.cupMap 1 hD' h₀ hc 0) (ψ := c₁ • S.capMap 1 hD' h₀ hc 0)
    (fun r R _ hR h => ⟨_, hup r R (agrees r R h hR)⟩)
    (fun R r hR _ h => ⟨_, hdown r R (agrees r R
      (fun x x' he hx => (h x' x he.symm (he ▸ hx)).symm) hR)⟩)
    (hup _ _ h₀) (hdown _ _ h₀)
    (fun j x hx => by
      rw [hcup, LinearMap.smul_apply]
      have := OnePigment.map_mem_part hloop (E.isDualWeb_resolution 1 _)
        (E'.isDualWeb_resolution 1 _) (fun k => .inl (hflow k)) hx
      cases pos <;> simp only [c₀, cond_true, cond_false, one_smul, neg_smul]
      exacts [neg_mem this, this])
    (fun j x hx => by
      rw [hcap, LinearMap.smul_apply]
      have := OnePigment.map_symm_mem_part hloop (E.isDualWeb_resolution 1 _)
        (E'.isDualWeb_resolution 1 _) (fun k => .inl (hflow k)) hx
      cases pos <;> simp only [c₁, cond_true, cond_false, one_smul, neg_smul]
      exacts [this, neg_mem this])
    (by rw [hcup, hcap, LinearMap.smul_comp, LinearMap.comp_smul, k₀, smul_smul, hcoef,
      neg_smul, one_smul, neg_neg])
    (by rw [hcup, hcap, LinearMap.smul_comp, LinearMap.comp_smul, k₁, smul_smul, mul_comm,
      hcoef, neg_smul, one_smul, neg_neg])
  have strandInner : ∀ (r : E.State) i, innerState E m r i = 0 := fun r i => by
    rw [innerState, dif_neg (by omega)]
  have curlInner : ∀ (R : E'.State), (∀ i, innerState E' m R i = 0) ↔
      innerState E' m R 0 = 0 := fun R => by
    refine ⟨fun h => h 0, fun h i => ?_⟩
    rcases i with - | i
    · exact h
    · rw [innerState, dif_neg (by omega)]
  have hforth : ∀ r R, tf (innerState E m r) (innerState E' m R) =
      OnePigment.zeroTerms [cup c₀ 0 0] (innerState E m r) (innerState E' m R) :=
    fun r R => by
      simp only [htf, OnePigment.zeroTerms, curlInner R, and_iff_right (strandInner r),
        (lists_one cup).1, (lists_one cup).2]
      cases pos <;> rfl
  have hback : ∀ R r, tg (innerState E' m R) (innerState E m r) =
      OnePigment.zeroTerms [cap c₁ 0 0] (innerState E' m R) (innerState E m r) :=
    fun R r => by
      simp only [htg, OnePigment.zeroTerms, curlInner R, and_iff_left (strandInner r),
        (lists_one cap).1, (lists_one cap).2]
      cases pos <;> rfl
  refine ⟨F, G, fun r R => ?_, fun R r => ?_, hFG⟩
  · rw [hforth]
    exact hF r R
  · rw [hback]
    exact hG R r

end Loop

variable {E E' : DrawnDiagram} {m : ℕ} {pos : Bool} (hA : AgreeOutside E E' disc m)
  (hs : SameInside strand E disc 0 m) (hs' : SameInside (curl pos) E' disc 0 m)
include hA hs hs'

open Classical in
/-- **The pieces of a standard curl with one pigment**, wherever it replaces a strand. -/
theorem exists_isHomotopyInverse_one :
    ∃ (F : GradedChainMap 1 E E' 0) (G : GradedChainMap 1 E' E 0),
      IsLocalMapWith disc m (forth 1 pos) F ∧ IsLocalMapWith disc m (back 1 pos) G ∧
        F.IsHomotopyInverse G := by
  obtain ⟨S, hS⟩ := exists_curlStraightening hA hs hs'
  have hc := arcEnd_loop hA hs'
  refine exists_isHomotopyInverse_of_loop hA hA.2.2.2.2.1 S hS (numCrossings_eq hs)
    (numCrossings_succ hs') rfl hc (cupTerm pos) (capTerm pos)
    (fun a => ⟨rfl, by simp [cupTerm, curlDots, LocalTerm.dots]⟩)
    (fun a => ⟨rfl, by simp [capTerm, curlDots, LocalTerm.dots]⟩)
    (fun r R h => ?_) (fun r R h => ?_) _ _ (fun _ _ => rfl) fun _ _ => rfl
  · obtain ⟨W, hW, hblock⟩ := exists_cupFoam (N := 1) hA hs hs' S hS h hc 0 0
    refine ⟨W, hW, hblock.unique ?_⟩
    convert SlabFoam.hasColourBlock_map ((S.isCycleStep_loop hA.2.2.2.2.1 h hc true).slab
      (dotPower 0)) (E.isDualWeb_resolution 1 r) (E'.isDualWeb_resolution 1 R) using 1
    · rfl
    · funext g z
      simp
  · obtain ⟨W, hW, hblock⟩ := exists_capFoam (N := 1) hA hs hs' S hS h hc 0 0
    refine ⟨W, hW, hblock.unique ?_⟩
    convert SlabFoam.hasColourBlock_map ((S.isCycleStep_loop hA.2.2.2.2.1 h hc true).symm.slab
      (dotPower 0)) (E'.isDualWeb_resolution 1 R) (E.isDualWeb_resolution 1 r) using 1
    · rfl
    · funext g z
      simp

end FoamCat.StandardCurl
