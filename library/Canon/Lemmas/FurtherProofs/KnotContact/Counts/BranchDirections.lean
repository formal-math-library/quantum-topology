/-
The directions of the necks of buildings with discs on top at the second positive puncture.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.DoubleNeckDirections
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.JoinedEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.BranchLetters

/-!
# The directions of the necks at a second positive puncture

Discs with two positive punctures run to buildings with a disc on top at the second one, or with
discs on top at both.  The disc at the second positive puncture is seen turned about.  The signs of
the discs, turned about or not, determine the direction in which the necks get longer.

## Main results

* `KnotContact.DiscKind.Count.isBranchDirection_right`: a disc on top at the second positive
  puncture.
* `KnotContact.DiscKind.Count.isBranchDirection_joined`: discs on top at both.
-/

open Set Filter Topology UpperHalfPlane FreeMonoid

noncomputable section

namespace KnotContact.DiscKind.Count

open Compactness Gluing

variable {K : SpaceKnot} {q : Space} {S : LinkCoordinates K q} {ι : Type} {𝒯 : Set Target}
  {T : Target} {L : Set Phase} {R δ : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord} {flip : ι → ι}
  {N : Phase → Phase} {κ₀ : ℤ →+ ℤ} {X Y : Type} {x : X → ι} {y : Y → ι} {k : ℕ}
  {β : Fin (k + 1) → Multiplicative (ℤ × ℤ)}
  {e : Fin k → Y} {m : ℤ} {κ : HalfMap → (ℍ → Phase) → ℤ} {G : FramedTarget} {r : Y → Vec}
  {cap cocap : Y → EndOperator} {σ τ : ℤˣ}

/-- The letters of a disc with two positive punctures, when a word is put in at the second one. -/
theorem prod_update_last (c : Fin k → Y) (w : FreeMonoid (Option Y)) :
    (List.ofFn (Function.update (fun i => of ((Fin.snoc (fun i => some (c i)) none :
      Fin (k + 1) → Option Y) i)) (Fin.last k) w)).prod =
        FreeMonoid.map some (List.ofFn fun i => of (c i)).prod * w := by
  rw [List.ofFn_succ', List.prod_concat, Function.update_self, map_list_prod, List.map_ofFn]
  congr 3
  funext i
  simp

/-- **The neck of a building with a disc on top at the second positive puncture.** -/
theorem isBranchDirection_right {𝒟 : DiscKind (Y × Y) Y} {second : 𝒟.Disc → ℝ} {a : Y × Y}
    {𝒟₀ : DiscKind Y Y} {C : 𝒟₀.Count} {P : 𝒟.Count} (hG : IsGluingSetting 𝒯 L R V N δ)
    (hT : T ∈ 𝒯) (hf : IsFlip V F flip)
    (h𝒟 : 𝒟.IsRealisedDouble second id T L R V F flip y y)
    (hS : 𝒟.scalings = Units.posSubgroup ℝ) (h𝒟₀ : 𝒟₀.IsRealised id T L R V F κ₀ y y)
    (t : RightJoined C P a (alternatingWord β e) m) {k' : ℕ}
    {D : MarkedDisc (𝒟.arity (P.disc t.1.centre) + 1) 3}
    (hD : IsMarkedDouble second id K q 𝒯 T L R V flip N y y _ D)
    {hk : k' + 1 = 𝒟₀.arity (C.disc t.1.top)} {E : MarkedDisc (k' + 1) 3}
    (hE : 𝒟₀.IsMarkedTurned 𝒯 T L R V flip N y y _ hk E) {ν : Type} [IsEmpty ν] {k₁ n₁ : ν → ℕ}
    {E' : ∀ i, MarkedDisc (k₁ i) (n₁ i)} {p : ν → Fin (k' + 1)}
    (hF : G.IsTame L ∧ G.SpansVelocities L) (hconic : G.IsConic L)
    (hTG : EqOn T.acs G.acs punctured) (hcap : ∀ b, (cap b).IsCap (r b))
    (hcocap : (cocap (𝒟₀.chord (C.disc t.1.top) t.1.letter)).IsCap
      (r (𝒟₀.chord (C.disc t.1.top) t.1.letter)) ∧ ∃ v, (cocap a.2).IsCap v)
    (hDs : D.IsSigned G (r (𝒟.top (P.disc t.1.centre)).1) (cap (𝒟.top (P.disc t.1.centre)).1)
      (Fin.snoc (α := fun _ => EndOperator) (fun i => cap (𝒟.chord (P.disc t.1.centre) i))
        (cocap (𝒟.top (P.disc t.1.centre)).2)) σ)
    (hEs : E.IsSigned G (r (𝒟₀.chord (C.disc t.1.top) (Fin.cast hk 0)))
      (cocap (𝒟₀.chord (C.disc t.1.top) (Fin.cast hk 0)))
      (Fin.snoc (α := fun _ => EndOperator)
        (fun i => cap (𝒟₀.chord (C.disc t.1.top) (Fin.cast hk i.succ)))
          (cocap (𝒟₀.top (C.disc t.1.top)))) τ)
    (hA : HasSlices 𝒟.scalings (𝒟.maps a (alternatingWord β e) m))
    (hκ : IsDirection 𝒟.scalings (𝒟.maps a (alternatingWord β e) m) κ)
    (hdir : G.Directs 𝒟.scalings (𝒟.maps a (alternatingWord β e) m)
      (fun b u => IsEndDisc T L R V b (y a.1)
        (Fin.snoc (fun i => y (e i)) (flip (y a.2)) : Fin (k + 1) → ι) u) (r a.1) 3 (cap a.1)
      (Fin.snoc (α := fun _ => EndOperator) (fun i => cap (e i)) (cocap a.2)) κ) :
    IsBranchDirection N D E E' (Fin.last _) p 𝒟.scalings (-1)
      (𝒟.maps a (alternatingWord β e) m) κ
        ((-1) ^ (∑ i, (cap (𝒟.chord (P.disc t.1.centre) i)).index) * (σ * τ) : ℤˣ) := by
  have := Fintype.ofIsEmpty (α := ν)
  have hl : t.1.letter = Fin.cast hk 0 := Fin.ext t.1.letter_eq
  have hinv := (h𝒟.hasScalings.resolve_right fun h1 => posSubgroup_ne_bot (hS.symm.trans h1.1)).2
  have hb := isBranch_right (E' := E') (p := p) hT hf h𝒟 hS h𝒟₀ t.1 hD hE
  rw [P.top_eq] at hDs
  rw [C.top_eq, ← hl] at hEs
  have hσ : ((((-1 : ℤˣ) : ℤˣ) : ℤ) : ℝ) = -1 := by simp
  rw [← hσ] at hb ⊢
  simp only [snoc_eq_elim y, snoc_eq_elim cap] at hdir
  refine (congrArg _ ?_).mp (hb.isBranchDirection_of_letters
    (z := fun b => b.elim (flip (y a.2)) y) (op := fun b => b.elim (cocap a.2) cap)
    (l₀ := Fin.snoc (fun i => some (𝒟.chord (P.disc t.1.centre) i)) none)
    (l₁ := Fin.snoc (fun i => some (𝒟₀.chord (C.disc t.1.top) (Fin.cast hk i.succ))) none)
    (l' := fun i => isEmptyElim i)
    (v := fun i => .of ((Fin.snoc (fun i => some (𝒟₀.chord (C.disc t.1.top) (Fin.cast hk i.succ)))
      none : Fin (k' + 1) → Option Y) i)) (C' := fun i => isEmptyElim i)
    (r₁ := r (𝒟₀.chord (C.disc t.1.top) t.1.letter)) (r' := fun i => isEmptyElim i)
    (τ' := fun i => isEmptyElim i) hG hF hF hTG (.inr ⟨rfl, hconic, hinv⟩)
    (.inl fun s hs y hy => hconic.matchesAt hs hy) hDs (by simpa using hEs)
    (fun i => isEmptyElim i) ⟨hcap _, by simpa using hcocap.1, fun i => isEmptyElim i⟩ ?_ ?_ ?_
    (fun i => isEmptyElim i) (fun i => isEmptyElim i) (fun _ _ => rfl) ?_ hA hκ hdir)
  · have h1 (f : Fin (𝒟.arity (P.disc t.1.centre) + 1) → ℕ) :
        ∑ j with j ≠ Fin.last _, f j = ∑ i : Fin (𝒟.arity (P.disc t.1.centre)), f i.castSucc := by
      rw [Finset.sum_filter, Fin.sum_univ_castSucc]
      simp [Fin.castSucc_ne_last]
    rw [h1]
    simp
  · rintro (_ | b)
    exacts [hcocap.2, ⟨_, hcap b⟩]
  · exact Fin.lastCases (fun h1 => (h1 rfl).elim) fun i _ => by simp
  · exact Fin.lastCases (fun _ => by simp) fun i _ => by simp
  · have h1 : (List.ofFn fun i => of (e i)).prod =
        (List.ofFn fun i => of (𝒟.chord (P.disc t.1.centre) i)).prod *
          (List.ofFn fun i => of (𝒟₀.chord (C.disc t.1.top) (Fin.cast hk i.succ))).prod :=
      (snd_alternatingWord β e).symm.trans ((congrArg Monoid.Coprod.snd (t.2.1.symm.trans
        (congrArg (P.toDiscCount.word t.1.centre * ·) (drop_ofFn_eq hk (C.arc t.1.top)
          (𝒟₀.chord (C.disc t.1.top)) t.1.letter_eq)))).trans ((map_mul _ _ _).trans
            (congrArg₂ (· * ·) (snd_alternatingWord ..) (snd_alternatingWord ..))))
    rw [prod_update_last, ofList_ofFn_snoc, h1, map_mul, mul_assoc]
    exact congrArg _ ((prod_ofFn_of _).trans (ofList_ofFn_snoc _))

/-- **The necks of a building with two discs on top.** -/
theorem isBranchDirection_joined {𝒟 : DiscKind (X × X) Y} {a : X × X} {𝒟' : DiscKind X Y}
    {C : 𝒟'.Count} (hG : IsGluingSetting 𝒯 L R V N δ) (hT : T ∈ 𝒯) (hf : IsFlip V F flip)
    (h𝒟' : 𝒟'.IsRealised id T L R V F κ₀ x y) (hS : 𝒟.scalings = ⊥) {T₀ : Target} (hT₀ : T₀ ∈ 𝒯)
    {𝒟₀ : DiscKind (Y × Y) Y} {second₀ : 𝒟₀.Disc → ℝ}
    (h𝒟₀ : 𝒟₀.IsRealisedDouble second₀ id T₀ L R V F flip y y)
    (hS₀ : 𝒟₀.scalings = Units.posSubgroup ℝ)
    (hlow : ∃ r > 0, ∀ z ∈ punctured, ‖z.2‖ ≤ r → T.acs z = T₀.acs z ∧ T.weight z = T₀.weight z)
    {P : 𝒟₀.Count} (t : Joined C P a (alternatingWord β e) m) {k' : ℕ}
    {D : MarkedDisc (𝒟'.arity (C.disc t.1.left)) 2} (hD : 𝒟'.IsMarked id 𝒯 T L R V N x y _ D)
    {D₀ : MarkedDisc (𝒟₀.arity (P.disc t.1.centre) + 1) 3}
    (hD₀ : IsMarkedDouble second₀ id K q 𝒯 T₀ L R V flip N y y _ D₀)
    {hk : k' + 1 = 𝒟'.arity (C.disc t.1.right)} {E : MarkedDisc (k' + 1) 2}
    (hE : 𝒟'.IsMarkedTurned 𝒯 T L R V flip N x y _ hk E) {G₀ : FramedTarget} {r₁ : X → Vec}
    {cap₁ cocap₁ : X → EndOperator} {τ' : ℤˣ} (hF : G.IsTame L ∧ G.SpansVelocities L)
    (hF₀ : G₀.IsTame L ∧ G₀.SpansVelocities L) (hTG : EqOn T.acs G.acs punctured)
    (hmatch : ∃ M > 0, ∀ s > 0, ∀ y : Phase, y.2 ≠ 0 → ‖y.2‖ < M → G.MatchesAt L G₀ s y)
    (hcap₁ : (cap₁ a.1).IsCap (r₁ a.1) ∧ ∃ v, (cocap₁ a.2).IsCap v)
    (hcap : ∀ b, (cap b).IsCap (r b))
    (hcocap : (cocap (𝒟'.chord (C.disc t.1.right) t.1.rightEnd)).IsCap
      (r (𝒟'.chord (C.disc t.1.right) t.1.rightEnd)))
    (hDs : D.IsSigned G (r₁ (𝒟'.top (C.disc t.1.left))) (cap₁ (𝒟'.top (C.disc t.1.left)))
      (fun i => cap (𝒟'.chord (C.disc t.1.left) i)) σ)
    (hD₀s : D₀.IsSigned G₀ (r (𝒟₀.top (P.disc t.1.centre)).1) (cap (𝒟₀.top (P.disc t.1.centre)).1)
      (Fin.snoc (α := fun _ => EndOperator) (fun i => cap (𝒟₀.chord (P.disc t.1.centre) i))
        (cocap (𝒟₀.top (P.disc t.1.centre)).2)) τ)
    (hEs : E.IsSigned G (r (𝒟'.chord (C.disc t.1.right) (Fin.cast hk 0)))
      (cocap (𝒟'.chord (C.disc t.1.right) (Fin.cast hk 0)))
      (Fin.snoc (α := fun _ => EndOperator)
        (fun i => cap (𝒟'.chord (C.disc t.1.right) (Fin.cast hk i.succ)))
          (cocap₁ (𝒟'.top (C.disc t.1.right)))) τ')
    (hA : HasSlices 𝒟.scalings (𝒟.maps a (alternatingWord β e) m))
    (hκ : IsDirection 𝒟.scalings (𝒟.maps a (alternatingWord β e) m) κ)
    (hdir : G.Directs 𝒟.scalings (𝒟.maps a (alternatingWord β e) m)
      (fun b u => IsEndDisc T L R V b (x a.1)
        (Fin.snoc (fun i => y (e i)) (flip (x a.2)) : Fin (k + 1) → ι) u) (r₁ a.1) 2 (cap₁ a.1)
      (Fin.snoc (α := fun _ => EndOperator) (fun i => cap (e i)) (cocap₁ a.2)) κ) :
    IsBranchDirection N D D₀ (fun _ : Unit => E) t.1.leftEnd (fun _ => Fin.last _) 𝒟.scalings 1
      (𝒟.maps a (alternatingWord β e) m) κ
        (-((-1) ^ (∑ i with i ≠ t.1.leftEnd, (cap (𝒟'.chord (C.disc t.1.left) i)).index) *
          (σ * τ * τ')) : ℤˣ) := by
  have hl : t.1.rightEnd = Fin.cast hk 0 := Fin.ext t.1.rightEnd_eq
  have hfree (j : Fin (𝒟₀.arity (P.disc t.1.centre) + 1))
      (hj : j ∉ range fun _ : Unit => Fin.last _) : ∃ i : Fin _, i.castSucc = j :=
    Fin.exists_castSucc_eq.2 fun h1 => hj ⟨(), h1.symm⟩
  have hb := isBranch_joined hT hf h𝒟' hT₀ h𝒟₀ hS₀ hlow t.1 hD hD₀ hE
  rw [C.top_eq] at hDs
  rw [P.top_eq] at hD₀s
  rw [C.top_eq, ← hl] at hEs
  have hσ : ((((1 : ℤˣ) : ℤˣ) : ℤ) : ℝ) = 1 := by simp
  rw [← hσ] at hb ⊢
  simp only [snoc_eq_elim y, snoc_eq_elim cap] at hdir
  refine (congrArg _ ?_).mp (hb.isBranchDirection_of_letters
    (z := fun b => b.elim (flip (x a.2)) y) (op := fun b => b.elim (cocap₁ a.2) cap)
    (l₀ := fun i => some (𝒟'.chord (C.disc t.1.left) i))
    (l₁ := Fin.snoc (fun i => some (𝒟₀.chord (P.disc t.1.centre) i)) none)
    (l' := fun _ => Fin.snoc
      (fun i => some (𝒟'.chord (C.disc t.1.right) (Fin.cast hk i.succ))) none)
    (v := Function.update (fun i => .of ((Fin.snoc (fun i => some (𝒟₀.chord (P.disc t.1.centre) i))
      none : Fin (_ + 1) → Option Y) i)) (Fin.last _) (.ofList (List.ofFn (Fin.snoc
        (fun i => some (𝒟'.chord (C.disc t.1.right) (Fin.cast hk i.succ))) none))))
    (τ' := fun _ => τ') hG hF hF₀ hTG (.inl ⟨hS, rfl⟩) (.inr ⟨hS, rfl, ?_, hmatch⟩) hDs hD₀s
    (fun _ => ⟨rfl, by simpa using hEs⟩) ⟨hcap₁.1, hcap _, fun _ => by simpa using hcocap⟩
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hA hκ hdir)
  · simp
  · intro j hj
    obtain ⟨j, rfl⟩ := hfree j hj
    simpa using h𝒟'.action_pos.2 _
  · rintro (_ | b)
    exacts [hcap₁.2, ⟨_, hcap b⟩]
  · exact fun _ _ => ⟨rfl, rfl⟩
  · intro j hj
    obtain ⟨j, rfl⟩ := hfree j hj
    simp
  · exact fun _ => Fin.lastCases (by simp) fun i => by simp
  · exact fun _ => Function.update_self ..
  · exact fun j hj => Function.update_of_ne (fun h1 => hj ⟨(), h1.symm⟩) ..
  · have h1 : (List.ofFn fun i => of (e i)).prod =
        ((List.ofFn fun i => of (𝒟'.chord (C.disc t.1.left) i)).take t.1.leftEnd).prod *
          (List.ofFn fun i => of (𝒟₀.chord (P.disc t.1.centre) i)).prod *
            (List.ofFn fun i => of (𝒟'.chord (C.disc t.1.right) (Fin.cast hk i.succ))).prod :=
      (snd_alternatingWord β e).symm.trans ((congrArg Monoid.Coprod.snd (t.2.1.symm.trans
        (congrArg (_ * ·) (drop_ofFn_eq hk (C.arc t.1.right)
          (𝒟'.chord (C.disc t.1.right)) t.1.rightEnd_eq)))).trans ((map_mul _ _ _).trans
            (congrArg₂ (· * ·) ((map_mul _ _ _).trans (congrArg₂ (· * ·) (snd_wordBefore ..)
              (snd_alternatingWord ..))) (snd_alternatingWord ..))))
    rw [prod_ofFn_update_last t.1.leftEnd_add_one, prod_update_last, ofList_ofFn_snoc,
      ofList_ofFn_snoc, h1, map_mul, map_mul, mul_assoc, mul_assoc, map_list_prod _ (List.take _ _),
      List.map_take, List.map_ofFn]
    rfl

end KnotContact.DiscKind.Count

end
