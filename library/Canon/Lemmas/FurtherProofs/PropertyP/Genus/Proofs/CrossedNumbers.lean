/-
The numbers of solutions on twisted spaces which are joined crosswise at a neck of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.LengthClass
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.ConstantWays
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.JoinedSigns
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.NetExchange
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.NeckMatrix
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SplitPieces

/-!
# Numbers for spaces which are joined crosswise

Two twisted spaces contain a neck of genus two, and a third one contains two of them.  Without its
necks it is the disjoint union of the first two spaces without theirs.  If there are copies of the
surface in the first two necks such that the numbers of solutions are not zero, then there are
copies in the necks of the third space with a number which is not zero.

## Main result

* `FurtherProofs.PropertyP.SurfaceNeck.IsCylinder.exists_number_ne_zero`
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate NNReal
open Set Function Manifold Filter
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

section Ends

variable {π : Bool → Unit × Bool → Bool} (hπ : ∀ a l, π (!a) l = !π a l)

include hπ

/-- Each end of one part lies at the neck where the same end of the other part does not lie. -/
theorem bijective_crossed (l : Unit × Bool) : Bijective fun a => π a l :=
  Finite.injective_iff_bijective.1 fun a a' h => by
    by_contra h'
    rw [← ne_eq, ← Bool.eq_not] at h'
    rw [h', hπ] at h
    exact Bool.not_ne_self _ h

/-- The ends of the two necks are those of the two parts. -/
theorem bijective_crossed_ends :
    Bijective fun e : Σ _ : Bool, Unit × Bool => (π e.1 e.2, tubeEnd.symm e.2.2) := by
  refine ⟨fun ⟨a, l⟩ ⟨a', l'⟩ h => ?_, fun ⟨j, σ⟩ => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain rfl : l = l' := Prod.ext rfl (tubeEnd.symm.injective h2)
    exact congrArg (Sigma.mk · l) ((bijective_crossed hπ l).1 h1)
  · obtain ⟨a, rfl⟩ := (bijective_crossed hπ ((), tubeEnd σ)).2 j
    exact ⟨⟨a, (), tubeEnd σ⟩, Prod.ext rfl (tubeEnd.symm_apply_apply σ)⟩

end Ends

variable {ϑ N : Type} [Fintype ϑ] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [MulAction (Fin 2 → ℤˣ) N] [IsManifold (𝓡 3) ∞ N]
  [CompactSpace N] [T2Space N] [Nonempty N] [MeasurableSpace N] [BorelSpace N]
  {o₁ : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o₁} {A : N → Matrix (Fin 4) (Fin 4) ℝ}
  {c : N → ℍ[ℝ]} {K : SurfaceNeck} {Φ : ℝ × N → K.piece}
  {P : Bool → NetPiece ϑ N (Unit × Bool) (Fin 3 → ℤˣ)} {O : NetPiece ϑ N (Bool × ℤˣ) (Fin 3 → ℤˣ)}
  {X : Bool → TwistedSpace} {Y : TwistedSpace} {k : ∀ a, K.piece → (X a).toPiece}
  {e : Bool → K.piece → Y.toPiece} {g : ∀ a, (P a).half.toPiece → (X a).toPiece}
  {g' : O.half.toPiece → Y.toPiece} {ε : Bool → ℤˣ} {ε' : ℤˣ}
  {p t : NetPiece ϑ N ℤˣ (Fin 3 → ℤˣ)} {T : NeckTerm f.isFrame (Fin 3 → ℤˣ)} {V : Set N}
  {r r' : ℝ≥0} {δ : ℝ} {π : Bool → Unit × Bool → Bool}

open LabelledHalf

open scoped Classical in
/-- **Copies of the surface in the necks of the joined space** `Y`, such that the number of
solutions is not zero.  The half `O` is the rest of `Y`, and it is the disjoint union of the rests
`P a` of the two other spaces.  The end `l` of the neck of `X a` becomes an end of the neck `π a l`
of `Y`. -/
theorem SurfaceNeck.IsCylinder.exists_number_ne_zero {ht : IsTwist f.toFun pairTwist}
    (hK : K.IsCylinder Φ f.toFun)
    -- the rests
    (hP : ∀ a, (P a).IsRest f.toFun (fun _ => A) (fun _ => c)
      (Equiv.prodCongr (Equiv.refl Unit) tubeEnd.symm) Φ (fun _ => k a) (g a) (ε a))
    (hO : O.IsRest f.toFun (fun _ => A) (fun _ => c) (Equiv.refl _) Φ e g' ε')
    (hPl : ∀ a, (P a).places = []) (hOl : O.places = []) (hπ : ∀ a, Bijective (π a))
    (hπ' : ∀ a l, π (!a) l = !π a l) (s : (∀ a, (P a).solutions) ≃ O.solutions)
    (hs : ∀ v a l, O.point (s v) (π a l, tubeEnd.symm l.2) = (P a).point (v a) l)
    (hOs : ∀ v, ∃ (φ : ∀ a, (P a).slices → O.slices) (j : _) (i : _),
      (O.solved r (s v)).IsSum (fun a => (P a).solved r (v a)) φ j i ∧
        ∀ a l y, φ a ((P a).copy l y) = O.copy (π a l, tubeEnd.symm l.2) y)
    -- the letter and the tube
    (hp : p.IsTube f.toFun A c [fun z => conj (K.plane (Φ z)) + 1]) (hq : t.IsTube f.toFun A c [])
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    (G : ℤˣ → ℝ) (hT : T.term.IsLoopSum ht V)
    (hPr : ∀ a, (P a).IsRegular r (fun l => tubeEnd.symm l.2) (fun _ => T) V
      (∑ l : Unit × Bool, G (tubeEnd.symm l.2) - (P a).half.degree δ))
    (hOr : O.IsRegular r Prod.snd (fun _ => T) V (∑ l : Bool × ℤˣ, G l.2 - O.half.degree δ))
    (hpr : p.IsRegular r (fun s => -s) (fun _ => T) V (∑ s, G (-s) - p.half.degree δ))
    (hqr : t.IsRegular r' (fun s => -s) (fun _ => T) V (-∑ s, G s - t.half.degree (-δ)))
    (τ : (Fin 3 → ℤˣ) ≃ t.solutions) (hτ : ∀ x, t.point (τ x) = fun _ => x)
    (hpp : ∀ v, p.point v 1 1 = p.point v 1 0 ∧ p.point v (-1) = nextSigns 1 1 (p.point v 1))
    -- the numbers
    {m : Bool → ℕ} (hm : ∀ a, number (X a) (K.places ((hP a).isPart ()) (m a + 5)) ≠ 0) :
    ∃ n : Bool → ℕ, number Y (K.allPlaces hO.isPart fun j => n j + 1) ≠ 0 := by
  obtain ⟨U, hU⟩ : ∃ U : Ultrafilter ℝ, (U : Filter ℝ) ≤ atTop := ⟨_, Ultrafilter.of_le _⟩
  -- the matrix
  let ι : Option Bool → Type := fun y => y.elim Bool fun _ => Unit
  let F : Option Bool → Type := fun y => y.elim (Bool × ℤˣ) fun _ => Unit × Bool
  let _ : ∀ y, Fintype (ι y) := fun y =>
    y.casesOn Bool.fintype fun _ => PUnit.fintype
  let _ : ∀ y, DecidableEq (ι y) := fun y =>
    y.casesOn instDecidableEqBool fun _ => instDecidableEqPUnit
  let _ : ∀ y, Fintype (F y) := fun y =>
    y.casesOn (instFintypeProd Bool ℤˣ) fun _ => instFintypeProd Unit Bool
  let _ : ∀ y, DecidableEq (F y) := fun y => y.casesOn
    (instDecidableEqProd (α := Bool) (β := ℤˣ)) fun _ => instDecidableEqProd (α := Unit) (β := Bool)
  have _ : ∀ y, Nonempty (ι y) := fun y => y.casesOn (⟨true⟩ : Nonempty Bool) fun _ => ⟨()⟩
  obtain ⟨δ', ζ, -, h1, h2⟩ := hK.exists_matrices (ι := ι) (E := F)
    (o := fun y => y.casesOn O P) (κ := Unit)
    (D := Unit) (A := fun _ => A) (c := fun _ => c) (p := fun _ => p) (t := fun _ => t)
    (T := fun _ => T) (d := fun _ _ => ())
    (η := fun y => y.casesOn (Equiv.refl _) fun _ => Equiv.prodCongr (Equiv.refl Unit) tubeEnd.symm)
    (X := fun y => y.casesOn Y X) (e := fun y => y.casesOn e fun a _ => k a)
    (g := fun y => y.casesOn g' g) (ε := fun y => y.casesOn ε' ε) (d₀ := fun _ _ => ())
    (J := ∅) (σ := fun _ _ => 0) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (Option.rec hO hP) (fun _ => hp) (fun _ => hq) hδ G (fun _ => hT) (Option.rec hOr hPr)
    (fun _ => hpr) (fun _ => hqr) (fun _ => τ) (fun _ => hτ) hU (fun _ h => h.elim)
  have h3 := h1 none
  have h4 := fun y => h1 (some y)
  obtain ⟨b, h5⟩ := h2 none
  choose b' h6 using fun y => h2 (some y)
  dsimp only [ι, F] at h3 h4 h5 h6
  clear h1 h2
  -- words of letters
  let C := Σ _ : Unit, p.solutions
  let start : C → Fin 3 → ℤˣ := fun c => p.point c.2 1
  let stop : C → Fin 3 → ℤˣ := fun c => p.point c.2 (-1)
  have hC : ∀ c, start c 1 = start c 0 ∧ stop c = nextSigns 1 1 (start c) := fun c => hpp c.2
  let Λ := SolvedChain.point (fun _ : Unit => p) fun _ _ => ()
  have hΛ : ∀ {w : List C} {x y : Unit × (Fin 3 → ℤˣ)}, Leads Λ x w y ↔
      IsWalk start stop x.2 w y.2 := fun {w x y} => by
    induction w generalizing x with
    | nil => exact ⟨congrArg Prod.snd, fun h => Prod.ext rfl h⟩
    | cons c w ih => exact and_congr ⟨congrArg Prod.snd, fun h => Prod.ext rfl h⟩ ih
  have hback : (∀ x, x 1 = x 0 → ∃ c, start c = x) → ∀ c, ∃ v, Leads Λ (Λ c (-1)) v (Λ c 1) :=
    fun h c => by
      obtain ⟨v, hv⟩ := exists_isWayOut_of_forall_start hC h (p := stop c) (q := start c)
        (by rw [(hC c).2]; rfl) (hC c).1 false
      exact ⟨v, hΛ.2 hv⟩
  -- the matrix
  let Q : Matrix (Fin 3 → ℤˣ) (Fin 3 → ℤˣ) ℤ := letterMatrix p.point fun z => (δ' () z : ℤ)
  have hQ : ∀ x y, Q x y ≠ 0 → ∃ c, start c = x ∧ stop c = y := fun x y h => by
    obtain ⟨z, hz, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨⟨(), z⟩, (Finset.mem_filter.1 hz).2⟩
  have hQw : ∀ n x y, (Q ^ n) x y ≠ 0 → ∃ w : List C, w.length = n ∧ IsWalk start stop x w y :=
    fun n => by
      induction n with
      | zero => exact fun x y h => ⟨[], rfl, not_not.1 fun h' => h (by
          rw [pow_zero, Matrix.one_apply_ne h'])⟩
      | succ n ih =>
        intro x y h
        rw [pow_succ', Matrix.mul_apply] at h
        obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        obtain ⟨c, rfl, rfl⟩ := hQ x z (left_ne_zero_of_mul hz)
        obtain ⟨w, hw, hw'⟩ := ih _ y (right_ne_zero_of_mul hz)
        exact ⟨c :: w, congrArg Nat.succ hw, rfl, hw'⟩
  -- the numbers for the first two spaces
  let S : ∀ a, Finset (P a).solutions := fun a => {v | HasTrivialEnds (P a).half.toPiece.frame
    pairTwist (P a).half.time ((P a).value v).1}
  let left : ∀ a, (P a).solutions → Fin 3 → ℤˣ := fun a v => (P a).point v ((), false)
  let right : ∀ a, (P a).solutions → Fin 3 → ℤˣ := fun a v => (P a).point v ((), true)
  let n : Bool → ℕ → ℤ := fun a m =>
    ∑ v ∈ S a, (ζ (some a) v : ℤ) * (Q ^ m) (left a v) (right a v)
  have h7 : ∀ a m, (4 ≤ m ∨ ∀ x, x 1 = x 0 → ∃ c, start c = x) →
      number (X a) (K.places ((hP a).isPart ()) m) = ε a * (b' a * n a m) := fun a m h => by
    have h7 := (h6 a (fun _ => List.replicate m ()) (fun _ => ?_) fun _ v x x' hv hvx k _ => ?_).2
      [] [] (hPl a ▸ .nil) .nil (by simp [IsSeparated]) (by simp)
    · have h8 : K.allPlaces (fun _ : Unit => (hP a).isPart ()) (fun _ => m) =
          K.places ((hP a).isPart ()) m := by simp [SurfaceNeck.allPlaces]
      rw [← h8]
      simp only [List.length_replicate, List.append_nil, List.map_replicate,
        List.prod_replicate] at h7
      refine h7.trans (congrArg (fun x : ℤ => (ε a : ℤ) * (b' a * x))
        (Finset.sum_congr rfl fun v _ => ?_))
      exact congrArg _ (Fintype.prod_unique (ι := Unit) _)
    · clear h
      induction m with
      | zero => exact Subsingleton.elim _ _
      | succ m ih => exact ⟨Subsingleton.elim _ _, ih⟩
    · refine hback (h.elim (fun h x' hx' => ?_) id) k
      obtain ⟨c, -, hc⟩ := exists_start_eq hC (hΛ.1 hvx)
        (h.trans_eq (by simpa using (congrArg List.length hv).symm)) hx'
      exact ⟨c, hc⟩
  have hstart : ∀ x, x 1 = x 0 → ∃ c, start c = x := fun x hx => by
    have h8 := hm false
    rw [h7 _ _ (.inl (by omega))] at h8
    obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (right_ne_zero_of_mul (right_ne_zero_of_mul h8))
    obtain ⟨w, hw, hw'⟩ := hQw _ _ _ (right_ne_zero_of_mul hv)
    obtain ⟨c, -, hc⟩ := exists_start_eq hC hw' (by omega) hx
    exact ⟨c, hc⟩
  -- the numbers for the joined space
  have hπ₁ := bijective_crossed hπ'
  have hπ₂ : ∀ a, π (!a) ((), true) = π a ((), false) := fun a => by
    have h8 := (hπ a).1.ne (show ((), true) ≠ ((), false) by simp)
    rw [hπ']
    revert h8
    cases π a ((), true) <;> cases π a ((), false) <;> simp
  let J : (P false).solutions × (P true).solutions ≃ ∀ a, (P a).solutions :=
    ⟨fun q a => a.casesOn q.1 q.2, fun v => (v false, v true), fun _ => rfl,
      fun v => funext fun a => by cases a <;> rfl⟩
  let n' : ℕ → ℕ → ℤ := fun k k' => ∑ x ∈ S false, ∑ y ∈ S true, (ζ none (s (J (x, y))) : ℤ) *
    ((Q ^ k) (left _ x) (right _ y) * (Q ^ k') (left _ y) (right _ x))
  have h8 : ∀ m : Bool → ℕ, number Y (K.allPlaces hO.isPart m) =
      ε' * (b * n' (m (π false ((), false))) (m (π true ((), false)))) := fun m => by
    have h8 := (h5 (fun j => List.replicate (m j) ()) (fun j => ?_) fun _ v x x' hv hvx k _ =>
      hback hstart k).2 [] [] (hOl ▸ .nil) .nil (by simp [IsSeparated]) (by simp)
    · simp only [List.length_replicate, List.append_nil, List.map_replicate,
        List.prod_replicate] at h8
      refine h8.trans (congrArg (fun x : ℤ => (ε' : ℤ) * (b * x)) ?_)
      simp only [n']
      rw [← Finset.sum_product']
      refine (Finset.sum_equiv (J.trans s) (fun q => ?_) fun q hq => ?_).symm
      · obtain ⟨φ, j, i, h9, -⟩ := hOs (J q)
        have h10 := h9.hasTrivialEnds_iff
        rw [Bool.forall_bool] at h10
        simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        exact h10.symm
      · have h9 : ∀ a, O.point (s (J q)) (π a ((), false), 1) = left a (J q a) :=
          fun a => hs (J q) a ((), false)
        have h10 : ∀ a, O.point (s (J q)) (π a ((), false), -1) = right (!a) (J q !a) :=
          fun a => (congrArg (fun j => O.point (s (J q)) (j, -1)) (hπ₂ a).symm).trans
            (hs (J q) (!a) ((), true))
        refine congrArg _ (Eq.trans ?_ ((hπ₁ ((), false)).prod_comp fun j =>
          (Q ^ m j) (O.point (s (J q)) (j, 1)) (O.point (s (J q)) (j, -1))))
        simp only [Fintype.prod_bool, h9, h10]
        exact mul_comm _ _
    · generalize m j = m
      induction m with
      | zero => exact Subsingleton.elim _ _
      | succ m ih => exact ⟨Subsingleton.elim _ _, ih⟩
  -- the signs
  let even : ∀ a, (P a).solutions → Prop := fun a v => ∀ l, (P a).point v l 1 = (P a).point v l 0
  have h9 : ∀ o (v : ∀ a, (P a).solutions) (v' : (P o).solutions), (∀ a, even a (v a)) →
      even o v' → ζ none (s v) * ζ (some o) v' = ζ (some o) (v o) * ζ none (s (update v o v')) := by
    intro o v v' hv hv'
    have hway : ∀ (l : Unit × Bool) {x y : Fin 3 → ℤˣ}, x 1 = x 0 → y 1 = y 0 →
        ∃ w, IsWayOut start stop l.2 x w y := fun l x y hx hy =>
      exists_isWayOut_of_forall_start hC hstart hx hy l.2
    let q₀ : Fin 3 → ℤˣ := fun _ => 1
    choose x hx using fun l => hway l (y := q₀) (hv o l) rfl
    choose x' hx' using fun l => hway l (y := q₀) (hv' l) rfl
    choose y hy using fun l : Unit × Bool => hway l (x := q₀) rfl (hv (!o) ((), !l.2))
    choose y' hy' using fun l : Unit × Bool => hway l (x := q₀) (y := q₀) rfl rfl
    have h := NetPiece.exchange_closings (κ := Unit) (D := Unit) (I := Unit) (J := Bool) (α := Bool)
      (E := fun _ => Unit × Bool) (d := fun _ => ()) (θ := fun _ => ()) (u := Equiv.refl _) (o := o)
      (π := π o) (g := fun a l => (π a l, tubeEnd.symm l.2)) (s := s) (P := P) (O := O)
      (p := fun _ => p) (t := fun _ => t) (T := fun _ => T) (A := fun _ => A) (c := fun _ => c)
      (δ := fun k => δ' k.1 k.2) (ζ := fun v => ζ none (s v)) (ζ' := ζ (some o))
      (l' := fun v k => (P !o).point (v ⟨!o, Bool.not_ne_self o⟩) ((), k.2))
      (fun _ => hT) (fun _ => hpr) (fun _ => hp.hasEnds) (fun _ => hqr) (fun _ => hq.hasEnds)
      (fun _ => τ) hU hPr (fun a => (hP a).hasEnds) (bijective_crossed_ends hπ') hOs hs
      (fun _ => rfl) (fun _ => rfl)
      (fun v a ha l => ?_) (fun v w hw => h3 (s v) w hw fun _ k _ => hback hstart k)
      (fun v w hw => h4 o v w hw fun _ k _ => hback hstart k)
      (a := v o) (a' := v') (b := some fun a => v a) (b' := none)
      (fun _ _ _ => rfl) hx hx' hy hy' ?_ ?_
    · have h10 : (Equiv.piSplitAt o fun a => (P a).solutions).symm (v', fun a => v a) =
          update v o v' := (Equiv.symm_apply_eq _).2 (Prod.ext (update_self o v' v).symm
        (funext fun a => show v a = update v o v' a from (update_of_ne a.2 v' v).symm))
      have h11 : (Equiv.piSplitAt o fun a => (P a).solutions).symm (v o, fun a => v a) = v :=
        (Equiv.piSplitAt o fun a => (P a).solutions).symm_apply_apply v
      simp only [closingSign, Option.elim, h10, h11] at h
      exact h
    · obtain rfl : a = !o := Bool.eq_not.2 ha
      rw [tubeEnd.apply_symm_apply]
    · have h10 : Injective fun k : Unit × Bool => (π o k, k.2) := fun k k' h =>
        (hπ o).1 (congrArg Prod.fst h)
      intro j
      obtain ⟨⟨⟨⟩, l⟩, rfl⟩ := (hπ o).2 j
      have h11 : ∀ l', l' ≠ l → ¬∃ k : Unit × Bool, (π o k, k.2) = (π o ((), l), l') :=
        fun l' hl ⟨k, hk⟩ => hl (by
          obtain ⟨h11, rfl⟩ := Prod.ext_iff.1 hk
          exact congrArg Prod.snd ((hπ o).1 h11))
      let F : Bool × Bool → Fin 3 → ℤˣ := fun k => (P !o).point (v !o) ((), k.2)
      cases l
      · exact (h10.extend_apply _ F ((), false)).trans
          (extend_apply' _ F _ (h11 true (by simp))).symm
      · exact (extend_apply' _ F _ (h11 false (by simp))).trans
          (h10.extend_apply (fun k => (P !o).point (v !o) ((), !k.2)) F ((), true)).symm
    · exact fun _ => rfl
  have h10 : ∃ χ : ℤˣ, ∀ x y, even false x → even true y →
      ζ none (s (J (x, y))) = χ * (ζ (some false) x * ζ (some true) y) := by
    by_cases h10 : ∃ v : ∀ a, (P a).solutions, ∀ a, even a (v a)
    · obtain ⟨v, hv⟩ := h10
      refine ⟨ζ none (s v) * ζ (some false) (v false) * ζ (some true) (v true), fun x y hx hy => ?_⟩
      have h11 := h9 false (J (x, y)) (v false) (Bool.rec hx hy) (hv false)
      have h12 := h9 true (J (v false, y)) (v true) (Bool.rec (hv false) hy) (hv true)
      have h13 : update (J (x, y)) false (v false) = J (v false, y) := by
        ext a
        cases a <;> rfl
      have h14 : update (J (v false, y)) true (v true) = v := by
        ext a
        cases a <;> rfl
      have h15 : ∀ a b c d a' b' c' : ℤˣ, a * b = c * d → d * a' = b' * c' →
          a = c' * b * a' * (c * b') := by decide
      exact h15 _ _ _ _ _ _ _ (h13 ▸ h11) (h14 ▸ h12)
    · exact ⟨1, fun x y hx hy => (h10 ⟨J (x, y), Bool.rec hx hy⟩).elim⟩
  obtain ⟨χ, h10⟩ := h10
  have hb : b ≠ 0 := fun h => by
    have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
    have := finite_signFunctions N
    have h11 := (h5 (fun _ => []) (fun _ => Subsingleton.elim _ _) fun _ _ _ _ _ _ k _ =>
      hback hstart k).1
    rw [h, zero_mul] at h11
    exact (Nat.mul_pos two_pos (pow_pos (Nat.card_pos (α := signFunctions N)) _)).ne h11
  have h11 : ∀ a, b' a ≠ 0 ∧ n a (m a + 5) ≠ 0 := fun a => by
    have h11 := hm a
    rw [h7 a (m a + 5) (.inr hstart)] at h11
    have h12 := right_ne_zero_of_mul h11
    exact ⟨Nat.cast_ne_zero.1 (left_ne_zero_of_mul h12), right_ne_zero_of_mul h12⟩
  have h12 : ∀ a k, n a (k + 1) ≠ 0 → k + 1 ≡ m a + 1 [MOD 4] := fun a k hk => by
    have h13 := length_modEq_of_number_ne_zero (hP a).isConnected
      ((h7 a (k + 1) (.inr hstart)).trans_ne (mul_ne_zero (ε a).ne_zero
        (mul_ne_zero (Nat.cast_ne_zero.2 (h11 a).1) hk))) (hm a)
    simp only [SurfaceNeck.places, Slab.length_places, List.length_replicate] at h13
    exact (Int.natCast_modEq_iff.1 h13).trans (Nat.add_modEq_right (a := m a + 1) (n := 4))
  obtain ⟨k, k', h13⟩ := exists_joined_ne_zero (M := Q) (t := S) (n := n) (m := m) (n' := n')
    (left := left) (right := right) (η := fun a v => (ζ (some a) v : ℤ)) (χ := χ)
    (ζ := fun x y => (ζ none (s (J (x, y))) : ℤ)) (fun x y h => by
      obtain ⟨c, rfl, rfl⟩ := hQ x y h
      exact hC c) (fun _ _ => rfl) (fun a => (h11 a).2) h12 χ.ne_zero
    (fun x _ y _ hx hx' hy hy' => by
      rw [h10 x y (fun ⟨_, l⟩ => ?_) fun ⟨_, l⟩ => ?_]
      · push_cast
        rfl
      · cases l
        exacts [hx.symm, hx'.symm]
      · cases l
        exacts [hy.symm, hy'.symm]) fun _ _ => rfl
  refine ⟨fun j => if j = π false ((), false) then k else k', ?_⟩
  rw [h8]
  have h14 : π true ((), false) ≠ π false ((), false) := fun h =>
    absurd ((hπ₁ ((), false)).1 h) (by simp)
  simp only [if_pos, if_neg h14]
  exact mul_ne_zero ε'.ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 hb) h13)

end FurtherProofs.PropertyP
