/-
The chain maps at a curl turning right as sums of pieces in the disc.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.RightCurlFoams
import Canon.Lemmas.FoamCategories.Reidemeister.CurlMove

/-!
# The maps of a curl turning right made of pieces

As at the standard curl: the plain piece one way and minus the dotted cup or cap the other way
give maps inverse up to homotopy whatever lies outside the disc.

* `FloerLinks.RightCurl.forth`, `FloerLinks.RightCurl.back`: the pieces of the two maps.
* `FloerLinks.RightCurl.exists_isHomotopyInverse`: the two maps.
-/

open GlFoam GlFoam.DrawnDiagram LinkPoly.FoamEvaluation MvPolynomial FoamCat

namespace FloerLinks.RightCurl

open FoamCat.StandardCurl (disc plainTerms dottedTerms sum_dotted)

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ}

/-- The pieces from the strand to the curl: at the smoothed curl the plain cup for a positive one
and minus the dotted cup for a negative one. -/
noncomputable def forth (N : ℕ) (pos : Bool) : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N) :=
  fun _ b =>
  if b 0 = 0 then
    bif pos then List.ofFn (plainTerms (cupTerm pos)) else List.ofFn (dottedTerms (cupTerm pos))
  else []

/-- The pieces from the curl to the strand: minus the dotted cap for a positive one and the plain
cap for a negative one. -/
noncomputable def back (N : ℕ) (pos : Bool) : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N) := fun a _ =>
  if a 0 = 0 then
    bif pos then List.ofFn (dottedTerms (capTerm pos)) else List.ofFn (plainTerms (capTerm pos))
  else []

section Maps

variable {E E' : DrawnDiagram} {m : ℕ} {pos : Bool} (hA : AgreeOutside E E' disc m)
  (hs : SameInside (strand) E disc 0 m) (hs' : SameInside (curl pos) E' disc 0 m)
include hA hs hs'

set_option maxHeartbeats 1000000 in
-- the families of local complexes are large terms to unify
open Classical in
/-- **The maps of a standard curl are made of the pieces**, whatever lies outside. -/
theorem exists_isHomotopyInverse (hN : 2 ≤ N) :
    ∃ (F : GradedChainMap N E E' 0) (G : GradedChainMap N E' E 0),
      IsLocalMapWith disc m (forth N pos) F ∧ IsLocalMapWith disc m (back N pos) G ∧
        F.IsHomotopyInverse G := by
  obtain ⟨S, hS⟩ := exists_curlStraightening hA hs hs'
  obtain ⟨-, hpos⟩ := exists_crossing hs'
  have hE : ∀ x, E.colour x = 1 := hA.2.2.2.1
  have hD' : ∀ x, E'.colour x = 1 := hA.2.2.2.2.1
  have hm := numCrossings_eq hs
  have hm' := numCrossings_succ hs'
  let eE : Fin m ⊕ Fin 0 ≃ Fin E.numCrossings := finSumFinEquiv.trans (finCongr hm.symm)
  let e : Fin m ⊕ Fin 1 ≃ Fin E'.numCrossings := finSumFinEquiv.trans (finCongr hm'.symm)
  have he : ∀ b, e (.inl b) = (S.crossing (eE (.inl b))).1 := fun b =>
    Fin.ext (hS (eE (.inl b))).symm
  have hec : e (.inr 0) = crossingIndex hs' := Fin.ext rfl
  have hc := arcEnd_loop hA hs'
  obtain ⟨M, hup, hdown, -, -, hcirc, hstrand, hcup, hcap⟩ :=
    CurlStraightening.exists_curlMaps_circle S hE hD' eE e he hec hc (N := N) (by omega)
  -- the choices
  have states : ∀ r : E.State, ∃ o, splitState hE eE (o, Fin.elim0) = r := fun r => by
    obtain ⟨⟨o, l⟩, rfl⟩ := (splitState hE eE).surjective r
    exact ⟨o, by rw [show l = Fin.elim0 from funext fun b => b.elim0]⟩
  have states' : ∀ R : E'.State, ∃ o v, splitState hD' e (o, fun _ => v) = R := fun R => by
    obtain ⟨⟨o, l⟩, rfl⟩ := (splitState hD' e).surjective R
    exact ⟨o, l 0, by rw [show l = fun _ => l 0 from funext fun b => by rw [Subsingleton.elim b 0]]⟩
  have inner : ∀ (o : Fin m → Fin 2) v,
      innerState E' m (splitState hD' e (o, fun _ => v)) 0 = (v : ℕ) := fun o v => by
    rw [innerState, dif_pos (by omega)]
    exact (congrArg (fun x => (splitState hD' e (o, fun _ => v) x : ℕ))
      (Fin.ext rfl : _ = e (.inr 0))).trans (val_splitState hD' e _ _)
  have outer : ∀ (o o' : Fin m → Fin 2) v,
      SameOuter E E' m (splitState hE eE (o, Fin.elim0)) (splitState hD' e (o', fun _ => v)) ↔
        o' = o := fun o o' v => by
    constructor
    · intro h
      funext b
      have := h (eE (.inl b)) (e (.inl b)) rfl b.2
      rw [val_splitState, val_splitState] at this
      exact Fin.ext this.symm
    · rintro rfl d d' hdd hd
      rw [show d = eE (.inl ⟨d, hd⟩) from Fin.ext rfl,
        show d' = e (.inl ⟨d, hd⟩) from Fin.ext hdd.symm, val_splitState, val_splitState]
      rfl
  have outer' : ∀ (o o' : Fin m → Fin 2) v,
      SameOuter E' E m (splitState hD' e (o, fun _ => v)) (splitState hE eE (o', Fin.elim0)) ↔
        o' = o := fun o o' v => by
    rw [eq_comm, ← outer o' o v]
    exact ⟨fun h d d' hdd hd => (h d' d hdd.symm (hdd ▸ hd)).symm,
      fun h d d' hdd hd => (h d' d hdd.symm (hdd ▸ hd)).symm⟩
  -- the foams
  have A : ∀ o, S.Agrees (splitState hE eE (o, Fin.elim0))
      (splitState hD' e (o, fun _ => 0)) 0 :=
    fun o => S.agrees_splitState hD' hE e eE he hec o fun _ => 0
  have sum_strand : ∀ o (p : {γ // γ ∈ (E.resolution (splitState hE eE (o, Fin.elim0))).colourings
        N} × Fin N) (t : ℕ),
      algebraMap (MvPolynomial (Fin N) ℤ) (RatFun (Fin N) ℤ)
          ((∑ a ∈ E'.pieceColour (splitState hD' e (o, fun _ => 0)) ((M.entries o).join p).1
            (.inr (crossingIndex hs', bigonEntry !false)), X a) ^ t) =
        varFun ((M.entries o).strand p.1) ^ t := fun o p t => by
    rw [hstrand o p, Finset.sum_singleton, map_pow]
    rfl
  have cupFoam : ∀ o (i t : ℕ), ∃ W : FoamBetween (E.resolution (splitState hE eE (o, Fin.elim0)))
        (E'.resolution (splitState hD' e (o, fun _ => 0))),
      (∀ a : SymPoly N ℤ, (cupTerm pos a i t).IsRealizedBy disc W) ∧
        StateSpace.foamMap N ℤ W = (M.cup i o).comp (M.dot o ^ t) := fun o i t => by
    obtain ⟨W, hW, hblock⟩ := exists_cupFoam (N := N) hA hs hs' S hS (A o) hc i t
    refine ⟨W, hW, hblock.unique ?_⟩
    convert ((M.block_dot o).pow t).comp (M.block_cup i o) using 1
    ext g z
    obtain ⟨p, rfl⟩ := (M.entries o).join.surjective z
    rw [(M.entries o).dot_eq hN, Matrix.diagonal_pow, Matrix.diagonal_mul, Matrix.of_apply,
      sum_strand, ← hcup i o, (M.entries o).cup_join]
    split_ifs with hp
    · subst hp; rfl
    · simp
  have capFoam : ∀ o (i t : ℕ), ∃ W : FoamBetween (E'.resolution (splitState hD' e
        (o, fun _ => 0))) (E.resolution (splitState hE eE (o, Fin.elim0))),
      (∀ a : SymPoly N ℤ, (capTerm pos a i t).IsRealizedBy disc W) ∧
        StateSpace.foamMap N ℤ W = (M.dot o ^ t).comp (M.cap i o) := fun o i t => by
    obtain ⟨W, hW, hblock⟩ := exists_capFoam (N := N) hA hs hs' S hS (A o) hc i t
    refine ⟨W, hW, hblock.unique ?_⟩
    convert (M.block_cap i o).comp ((M.block_dot o).pow t) using 1
    ext z g
    obtain ⟨p, rfl⟩ := (M.entries o).join.surjective z
    rw [(M.entries o).dot_eq hN, Matrix.diagonal_pow, Matrix.mul_diagonal, Matrix.of_apply,
      sum_strand, ← hcap i o, (M.entries o).cap_join]
    split_ifs with hp
    · subst hp; exact mul_comm _ _
    · simp
  choose Wcup hWcup hMcup using cupFoam
  choose Wcap hWcap hMcap using capFoam
  -- the lists as maps
  have cupPlain : ∀ o, M.cup 0 o = ∑ k : Fin 1,
      (plainTerms (cupTerm pos) k).coeff • StateSpace.foamMap N ℤ (Wcup o 0 0) := fun o => by
    rw [Fin.sum_univ_one, hMcup, pow_zero]
    show _ = (1 : SymPoly N ℤ) • _
    rw [one_smul]
    rfl
  have capPlain : ∀ o, M.cap 0 o = ∑ k : Fin 1,
      (plainTerms (capTerm pos) k).coeff • StateSpace.foamMap N ℤ (Wcap o 0 0) := fun o => by
    rw [Fin.sum_univ_one, hMcap, pow_zero]
    show _ = (1 : SymPoly N ℤ) • _
    rw [one_smul]
    rfl
  have cupDotted : ∀ o, -CurlMaps.dottedCup M o = ∑ k,
      (dottedTerms (cupTerm pos) k).coeff • StateSpace.foamMap N ℤ
        (Wcup o (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2) := fun o => by
    refine LinearMap.ext fun x => ?_
    simp only [CurlMaps.dottedCup, CurlMaps.strandCoeff, hMcup,
      LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      map_sum, map_smul]
    rw [sum_dotted, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← neg_smul, Nat.add_sub_cancel_left]
    rfl
  have capDotted : ∀ o, -CurlMaps.dottedCap M o = ∑ k,
      (dottedTerms (capTerm pos) k).coeff • StateSpace.foamMap N ℤ
        (Wcap o (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2) := fun o => by
    refine LinearMap.ext fun x => ?_
    simp only [CurlMaps.dottedCap, CurlMaps.strandCoeff, hMcap, LinearMap.neg_apply,
      LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    rw [sum_dotted, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← neg_smul, Nat.add_sub_cancel_left]
    rfl
  -- a map with the components of one of them
  have forthLocal : ∀ (F : GradedChainMap N E E' 0) {n : ℕ} (T : Fin n → LocalTerm N)
      (W : ∀ o, Fin n → FoamBetween (E.resolution (splitState hE eE (o, Fin.elim0)))
        (E'.resolution (splitState hD' e (o, fun _ => 0)))),
      (∀ o k, (T k).IsRealizedBy disc (W o k)) →
      (∀ o, F.component (splitState hE eE (o, Fin.elim0)) (splitState hD' e (o, fun _ => 0)) =
        ∑ k, (T k).coeff • StateSpace.foamMap N ℤ (W o k)) →
      (∀ o o' v, ¬ (o' = o ∧ v = 0) →
        F.component (splitState hE eE (o, Fin.elim0)) (splitState hD' e (o', fun _ => v)) = 0) →
      IsLocalMapWith disc m (fun _ b => if b 0 = 0 then List.ofFn T else []) F := by
    intro F n T W hW hF hF0
    refine isLocalMapWith_ofFn F T (fun _ b => b 0 = 0) (fun r R h => ?_) fun r R h h' => ?_
    all_goals
      obtain ⟨o, rfl⟩ := states r
      obtain ⟨o', v, rfl⟩ := states' R
    · exact hF0 o o' v fun q => h ⟨(outer o o' v).2 q.1, by rw [inner, q.2]; rfl⟩
    · obtain rfl := (outer o o' v).1 h
      obtain rfl : v = 0 := Fin.ext ((inner o' v).symm.trans h')
      exact ⟨W o', hW o', hF o'⟩
  have backLocal : ∀ (G : GradedChainMap N E' E 0) {n : ℕ} (T : Fin n → LocalTerm N)
      (W : ∀ o, Fin n → FoamBetween (E'.resolution (splitState hD' e (o, fun _ => 0)))
        (E.resolution (splitState hE eE (o, Fin.elim0)))),
      (∀ o k, (T k).IsRealizedBy disc (W o k)) →
      (∀ o, G.component (splitState hD' e (o, fun _ => 0)) (splitState hE eE (o, Fin.elim0)) =
        ∑ k, (T k).coeff • StateSpace.foamMap N ℤ (W o k)) →
      (∀ o o' v, ¬ (o' = o ∧ v = 0) →
        G.component (splitState hD' e (o, fun _ => v)) (splitState hE eE (o', Fin.elim0)) = 0) →
      IsLocalMapWith disc m (fun a _ => if a 0 = 0 then List.ofFn T else []) G := by
    intro G n T W hW hG hG0
    refine isLocalMapWith_ofFn G T (fun a _ => a 0 = 0) (fun R r h => ?_) fun R r h h' => ?_
    all_goals
      obtain ⟨o', rfl⟩ := states r
      obtain ⟨o, v, rfl⟩ := states' R
    · exact hG0 o o' v fun q => h ⟨(outer' o o' v).2 q.1, by rw [inner, q.2]; rfl⟩
    · obtain rfl := (outer' o o' v).1 h
      obtain rfl : v = 0 := Fin.ext ((inner o' v).symm.trans h')
      exact ⟨W o', hW o', hG o'⟩
  cases pos
  · obtain ⟨F, G, hFG, hF, hF0, hG, hG0⟩ :=
      CurlStraightening.exists_isHomotopyInverse_negative S hE hD' eE e he hec hN (fun _ => rfl)
        (fun _ => rfl) M hcirc (fun h => Bool.false_ne_true (hpos.1 h)) hup
    exact ⟨F, G,
      forthLocal F (dottedTerms (cupTerm false)) _ (fun o k => hWcup o _ _ _)
        (fun o => (hF o).trans (cupDotted o)) hF0,
      backLocal G (plainTerms (capTerm false)) _ (fun o k => hWcap o 0 0 1)
        (fun o => (hG o).trans (capPlain o)) hG0, hFG⟩
  · obtain ⟨F, G, hFG, hF, hF0, hG, hG0⟩ :=
      CurlStraightening.exists_isHomotopyInverse_positive S hE hD' eE e he hec hN (fun _ => rfl)
        (fun _ => rfl) M hcirc (hpos.2 rfl) hdown
    exact ⟨F, G,
      forthLocal F (plainTerms (cupTerm true)) _ (fun o k => hWcup o 0 0 1)
        (fun o => (hF o).trans (cupPlain o)) hF0,
      backLocal G (dottedTerms (capTerm true)) _ (fun o k => hWcap o _ _ _)
        (fun o => (hG o).trans (capDotted o)) hG0, hFG⟩

end Maps

end FloerLinks.RightCurl
