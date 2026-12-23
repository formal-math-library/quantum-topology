/-
The directions of the necks of buildings of counted discs with two positive punctures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.NeckDirections
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.DoubleStars

/-!
# The directions of the necks of discs with two positive punctures

The necks of the buildings of rigid discs one of which has two positive punctures get longer in the
directions of their signs as well: in that of the sign if a disc hangs at a letter, and in the
opposite direction if discs hang at all letters.

## Main results

* `KnotContact.DiscKind.Count.isNeckDirection_hanging_double`: buildings with one disc hanging.
* `KnotContact.DiscKind.Count.isNeckDirection_covered_double`: buildings with discs at all letters.

Role: lemma.
-/

open Set Filter Topology UpperHalfPlane

noncomputable section

namespace KnotContact.DiscKind.Count

open Compactness Gluing

/-- The letters of a disc whose last puncture is a positive one, which has the letter `none`. -/
theorem prod_snoc_eq {Y : Type} {k K : ℕ} {v : Fin k → FreeMonoid Y} {e : Fin K → Y}
    (h : (List.ofFn v).prod = .ofList (List.ofFn e)) :
    (List.ofFn (Fin.snoc (fun i => FreeMonoid.map some (v i)) (.of none) :
      Fin (k + 1) → FreeMonoid (Option Y))).prod =
        .ofList (List.ofFn (Fin.snoc (fun i => some (e i)) none : Fin (K + 1) → Option Y)) := by
  rw [List.ofFn_succ', List.ofFn_succ', List.concat_eq_append, List.concat_eq_append,
    List.prod_append, FreeMonoid.ofList_append]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have h1 : (List.ofFn fun i => FreeMonoid.map some (v i)).prod =
      .ofList (List.ofFn fun i => some (e i)) := by
    have h1 := congrArg (FreeMonoid.map some) h
    rw [map_list_prod, List.map_ofFn] at h1
    refine h1.trans ?_
    rw [← FreeMonoid.ofList_map, List.map_ofFn]
    rfl
  rw [h1]
  simp

/-- The letters of a disc with two positive punctures, when a word is put in at one of the other
punctures. -/
theorem prod_update_castSucc_eq {Y : Type} {k k' K : ℕ} {α : Fin (k + 1) → Multiplicative (ℤ × ℤ)}
    {α' : Fin (k' + 1) → Multiplicative (ℤ × ℤ)} {β : Fin (K + 1) → Multiplicative (ℤ × ℤ)}
    {l : Fin k → Y} {i₀ : Fin k} {l' : Fin k' → Y} {e : Fin K → Y}
    (h : substWord α (Function.update (fun i => chordLetter (l i)) i₀ (alternatingWord α' l')) =
      alternatingWord β e) :
    (List.ofFn (Function.update (fun i => .of ((Fin.snoc (fun i => some (l i)) none :
      Fin (k + 1) → Option Y) i)) i₀.castSucc (.ofList (List.ofFn fun i => some (l' i))))).prod =
        FreeMonoid.ofList (List.ofFn (Fin.snoc (fun i => some (e i)) none :
          Fin (K + 1) → Option Y)) := by
  rw [← prod_snoc_eq (prod_update_eq h)]
  refine congrArg (fun v => (List.ofFn v).prod) (funext (Fin.lastCases ?_ fun i => ?_))
  · rw [Function.update_of_ne (Fin.castSucc_lt_last _).ne', Fin.snoc_last, Fin.snoc_last]
  · rw [Fin.snoc_castSucc (α := fun _ => FreeMonoid (Option Y))]
    obtain rfl | hi := eq_or_ne i i₀
    · rw [Function.update_self, Function.update_self, ← FreeMonoid.ofList_map, List.map_ofFn]
      rfl
    · rw [Function.update_of_ne hi, Function.update_of_ne fun h => hi (Fin.castSucc_injective _ h),
        Fin.snoc_castSucc]
      rfl

/-- The product over a list with another last entry. -/
theorem prod_ofFn_update_last {M : Type*} [Monoid M] {k : ℕ} {j : Fin k}
    (hj : (j : ℕ) + 1 = k) (f : Fin k → M) (x : M) :
    (List.ofFn (Function.update f j x)).prod = ((List.ofFn f).take j).prod * x := by
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨j, hj.symm⟩
  obtain rfl : j = Fin.last k := Fin.ext (Nat.succ_injective hj)
  rw [List.ofFn_succ', List.prod_concat, Function.update_self, List.ofFn_succ' (f := f),
    List.concat_eq_append, List.take_left' (by simp)]
  congr 3
  funext i
  rw [Function.update_of_ne i.castSucc_lt_last.ne]

/-- The letters of a disc before the letter `i`. -/
theorem snd_wordBefore {R X Y : Type} (C : DiscCount R X Y) {c : X} (D : C.disc c)
    (i : Fin (C.arity D)) : Monoid.Coprod.snd (C.wordBefore D i) =
      ((List.ofFn fun j => FreeMonoid.of (C.chord D j)).take i).prod := by
  rw [DiscCount.wordBefore, map_mul, map_list_prod, List.map_take, List.map_ofFn,
    Monoid.Coprod.snd_apply_inl, one_mul]
  rfl

/-- Letters with `none` after them. -/
theorem ofList_ofFn_snoc {Y : Type} {k : ℕ} (e : Fin k → Y) :
    FreeMonoid.ofList (List.ofFn (Fin.snoc (fun i => some (e i)) none : Fin (k + 1) → Option Y)) =
      FreeMonoid.map some (List.ofFn fun i => FreeMonoid.of (e i)).prod * .of none := by
  rw [← prod_ofFn_of, List.ofFn_succ', List.prod_concat, map_list_prod, List.map_ofFn]
  simp [Function.comp_def]

/-- Values at the letters of a disc with two positive punctures. -/
theorem snoc_eq_elim {Y W : Type*} {k : ℕ} (f : Y → W) (b : W) (c : Fin k → Y) :
    (Fin.snoc (fun i => f (c i)) b : Fin (k + 1) → W) =
      fun i => Option.elim ((Fin.snoc (fun i => some (c i)) none : Fin (k + 1) → Option Y) i) b f :=
  funext (Fin.lastCases (by simp) fun i => by simp)

variable {K : SpaceKnot} {q : Space} {S : LinkCoordinates K q} {ι : Type} {𝒯 : Set Target}
  {T : Target} {L : Set Phase} {R δ : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord} {flip : ι → ι}
  {N : Phase → Phase} {κ₀ : ℤ →+ ℤ} {X Y : Type} {𝒟 : DiscKind (X × X) Y} {second : 𝒟.Disc → ℝ}
  {x : X → ι} {y : Y → ι} {a : X × X} {k n : ℕ} {β : Fin (k + 1) → Multiplicative (ℤ × ℤ)}
  {e : Fin k → Y} {m : ℤ} {κ : HalfMap → (ℍ → Phase) → ℤ} {G : FramedTarget} {r : X → Vec}
  {cap cocap : X → EndOperator} {cap₀ : Y → EndOperator}

/-- **The neck of a building with one disc hanging at a letter** gets longer in the direction of the
sign of the building, when the upper disc has two positive punctures. -/
theorem isNeckDirection_hanging_double {P : 𝒟.Count} (hG : IsGluingSetting 𝒯 L R V N δ)
    (hT : T ∈ 𝒯) (h𝒟 : 𝒟.IsRealisedDouble second id T L R V F flip x y) {T₀ : Target} (hT₀ : T₀ ∈ 𝒯)
    {𝒟₀ : DiscKind Y Y} (h𝒟₀ : 𝒟₀.IsRealised id T₀ L R V F κ₀ y y)
    (hS₀ : 𝒟₀.scalings = Units.posSubgroup ℝ)
    (hlow : 𝒟.scalings = Units.posSubgroup ℝ ∧ T.IsSame T₀ ∨ 𝒟.scalings = ⊥ ∧ ∃ r > 0,
      ∀ z ∈ punctured, ‖z.2‖ ≤ r → T.acs z = T₀.acs z ∧ T.weight z = T₀.weight z)
    {C₀ : 𝒟₀.Count} (t : P.Hanging C₀ a (alternatingWord β e) m)
    {D : MarkedDisc (𝒟.arity (P.disc t.1.1) + 1) n}
    (hD : IsMarkedDouble second id K q 𝒯 T L R V flip N x y _ D)
    {E : MarkedDisc (𝒟₀.arity (C₀.disc t.1.2.2)) 3} (hE : 𝒟₀.IsMarked id 𝒯 T₀ L R V N y y _ E)
    {G₀ : FramedTarget} {r₀ : Y → Vec} {deg : Y → ℕ} (hF : G.IsTame L ∧ G.SpansVelocities L)
    (hF₀ : G₀.IsTame L ∧ G₀.SpansVelocities L) (hTG : EqOn T.acs G.acs punctured)
    (hconic : 𝒟.scalings ≠ ⊥ → G.IsConic L)
    (hmatch : (∀ s > 0, ∀ y : Phase, y.2 ≠ 0 → G.MatchesAt L G₀ s y) ∨ 𝒟.scalings = ⊥ ∧
      ∃ M > 0, ∀ s > 0, ∀ y : Phase, y.2 ≠ 0 → ‖y.2‖ < M → G.MatchesAt L G₀ s y)
    (hcap : (cap a.1).IsCap (r a.1) ∧ ∃ v, (cocap a.2).IsCap v) (hcap₀ : ∀ b, (cap₀ b).IsCap (r₀ b))
    (hdeg : ∀ b, (-1 : ℤˣ) ^ (cap₀ b).index = (-1) ^ deg b)
    (hDs : D.IsSigned G (r (𝒟.top (P.disc t.1.1)).1) (cap (𝒟.top (P.disc t.1.1)).1)
      (Fin.snoc (α := fun _ => EndOperator) (fun i => cap₀ (𝒟.chord (P.disc t.1.1) i))
        (cocap (𝒟.top (P.disc t.1.1)).2)) (P.sign t.1.1))
    (hEs : E.IsSigned G₀ (r₀ (𝒟₀.top (C₀.disc t.1.2.2))) (cap₀ (𝒟₀.top (C₀.disc t.1.2.2)))
      (fun i => cap₀ (𝒟₀.chord (C₀.disc t.1.2.2) i)) (C₀.sign t.1.2.2))
    (hA : HasSlices 𝒟.scalings (𝒟.maps a (alternatingWord β e) m))
    (hκ : IsDirection 𝒟.scalings (𝒟.maps a (alternatingWord β e) m) κ)
    (hdir : G.Directs 𝒟.scalings (𝒟.maps a (alternatingWord β e) m)
      (fun b u => IsEndDisc T L R V b (x a.1)
        (Fin.snoc (fun i => y (e i)) (flip (x a.2)) : Fin (k + 1) → ι) u) (r a.1) n (cap a.1)
      (Fin.snoc (α := fun _ => EndOperator) (fun i => cap₀ (e i)) (cocap a.2)) κ) :
    IsNeckDirection N D (fun _ : Unit => E) (fun _ => t.1.2.1.castSucc) 𝒟.scalings 𝒟₀.scalings
      (𝒟.maps a (alternatingWord β e) m) κ (hangingSign deg t) := by
  obtain ⟨δ', -, hs⟩ := exists_isStar_hanging_double hG hT h𝒟 hT₀ h𝒟₀ hS₀ hlow t hD hE (Fin 1)
  obtain ⟨h₁, v, h₂⟩ := hcap
  rw [P.top_eq] at hDs
  rw [C₀.top_eq] at hEs
  have hn : 𝒟.scalings = ⊥ ∧ n = 2 ∨ 𝒟.scalings ≠ ⊥ ∧ n = 3 ∧ G.IsConic L := by
    refine hD.card.imp_right fun ⟨h1, h2⟩ => ?_
    have h3 : 𝒟.scalings ≠ ⊥ := h1 ▸ posSubgroup_ne_bot
    exact ⟨h3, h2, hconic h3⟩
  have hS : 𝒟.scalings ⊓ 𝒟₀.scalings = 𝒟.scalings := by
    rw [hS₀]
    exact hlow.elim (fun h1 => by rw [h1.1, inf_idem]) fun h1 => by rw [h1.1, bot_inf_eq]
  rw [snoc_eq_elim y] at hs
  rw [snoc_eq_elim cap₀] at hDs
  simp only [snoc_eq_elim y, snoc_eq_elim cap₀] at hdir
  have hstar : IsSignedStar 𝒯 L R V N δ' D (fun _ : Fin 1 => E) (fun _ => t.1.2.1.castSucc)
      (x a.1) _ _ _ G (fun _ => G₀) (r a.1)
      (fun i => Option.elim ((Fin.snoc (fun i => some (𝒟.chord (P.disc t.1.1) i)) none :
        Fin (𝒟.arity (P.disc t.1.1) + 1) → Option Y) i) v r₀) (cap a.1) _
      (fun _ i => cap₀ _) (P.sign t.1.1) (fun _ => C₀.sign t.1.2.2) :=
    { hs with
      isSetting := hG.toIsSetting
      isRetraction := hG.isRetraction
      strictMono := Subsingleton.strictMono _
      isTame := hF
      isTame_lower := fun _ => hF₀
      isCap := ⟨h₁, fun i => by
        cases (Fin.snoc (fun i => some (𝒟.chord (P.disc t.1.1) i)) none :
          Fin (𝒟.arity (P.disc t.1.1) + 1) → Option Y) i
        exacts [h₂, hcap₀ _], fun _ _ => ⟨_, hcap₀ _⟩⟩
      isSigned := ⟨by omega, hDs⟩
      isSigned_lower := fun _ => ⟨by norm_num, by simpa using hEs⟩ }
  refine (congrArg _ ?_).mp (hstar.isNeckDirection_of_letters
    (z := fun b => b.elim (flip (x a.2)) y) (op := fun b => b.elim (cocap a.2) cap₀)
      (l' := fun i => some (𝒟₀.chord (C₀.disc t.1.2.2) i)) hF hT hTG
        (fun s b hb _ => h𝒟.hasScalings.isSame_scale_exp hb) hn
          (hmatch.imp_right fun h => ⟨h.1, fun _ => h𝒟.action_pos.2 _, h.2⟩)
            ?_ (hS.symm ▸ hA) (hS.symm ▸ hκ) (by simpa only [hS] using hdir))
  · rw [Finset.sum_filter, Fin.sum_univ_castSucc, if_neg (Fin.castSucc_lt_last _).not_gt, add_zero,
      ← Finset.sum_filter]
    simp only [Fin.castSucc_lt_castSucc_iff, Fin.snoc_castSucc, Option.elim_some,
      ← Finset.prod_pow_eq_pow_sum, hdeg, hangingSign]
    push_cast
    ring
  · exact prod_update_castSucc_eq t.2.1

/-- **The necks of a building with discs at all letters** get longer in the direction opposite to
the sign of the building, when the upper disc has two positive punctures. -/
theorem isNeckDirection_covered_double {𝒟' : DiscKind X Y} {C : 𝒟'.Count}
    (hG : IsGluingSetting 𝒯 L R V N δ) (hT : T ∈ 𝒯) (hS : 𝒟.scalings = ⊥)
    (h𝒟' : 𝒟'.IsRealised id T L R V F κ₀ x y) (hS' : 𝒟'.scalings = ⊥) {T₁ : Target} (hT₁ : T₁ ∈ 𝒯)
    {back : HalfMap → HalfMap} {𝒟₁ : DiscKind (X × X) X} {second₁ : 𝒟₁.Disc → ℝ}
    (h𝒟₁ : 𝒟₁.IsRealisedDouble second₁ back T₁ L R V F flip x x)
    (hS₁ : 𝒟₁.scalings = Units.posSubgroup ℝ)
    (htop : ∃ r, ∀ z ∈ punctured, r ≤ ‖z.2‖ → T.acs z = T₁.acs z ∧ T.weight z = T₁.weight z)
    {P : 𝒟₁.Count} (t : P.Covered C a (alternatingWord β e) m)
    {D : MarkedDisc (𝒟₁.arity (P.disc t.1.1) + 1) 3}
    (hD : IsMarkedDouble second₁ back K q 𝒯 T₁ L R V flip N x x _ D)
    {E : ∀ i, MarkedDisc (𝒟'.arity (C.disc (t.1.2 i))) 2}
    (hE : ∀ i, 𝒟'.IsMarked id 𝒯 T L R V N x y _ (E i)) {G₁ : FramedTarget}
    (hF : G.IsTame L ∧ G.SpansVelocities L) (hF₁ : G₁.IsTame L ∧ G₁.SpansVelocities L)
    (hTG : EqOn T.acs G.acs punctured)
    (hmatch : ∃ M, ∀ s > 0, ∀ y : Phase, M < ‖y.2‖ → G.MatchesAt L G₁ s y)
    (hcap : (∀ a, (cap a).IsCap (r a)) ∧ ∃ v, (cocap a.2).IsCap v)
    (hcap₀ : ∀ b, ∃ v, (cap₀ b).IsCap v)
    (hDs : D.IsSigned G₁ (r (𝒟₁.top (P.disc t.1.1)).1) (cap (𝒟₁.top (P.disc t.1.1)).1)
      (Fin.snoc (α := fun _ => EndOperator) (fun i => cap (𝒟₁.chord (P.disc t.1.1) i))
        (cocap (𝒟₁.top (P.disc t.1.1)).2)) (P.sign t.1.1))
    (hEs : ∀ i, (E i).IsSigned G (r (𝒟'.top (C.disc (t.1.2 i)))) (cap (𝒟'.top (C.disc (t.1.2 i))))
      (fun j => cap₀ (𝒟'.chord (C.disc (t.1.2 i)) j)) (C.sign (t.1.2 i)))
    (hA : HasSlices 𝒟.scalings (𝒟.maps a (alternatingWord β e) m))
    (hκ : IsDirection 𝒟.scalings (𝒟.maps a (alternatingWord β e) m) κ)
    (hdir : G.Directs 𝒟.scalings (𝒟.maps a (alternatingWord β e) m)
      (fun b u => IsEndDisc T L R V b (x a.1)
        (Fin.snoc (fun i => y (e i)) (flip (x a.2)) : Fin (k + 1) → ι) u) (r a.1) 2 (cap a.1)
      (Fin.snoc (α := fun _ => EndOperator) (fun i => cap₀ (e i)) (cocap a.2)) κ) :
    IsNeckDirection N D E Fin.castSucc 𝒟₁.scalings 𝒟'.scalings
      (𝒟.maps a (alternatingWord β e) m) κ (-coveredSign t) := by
  obtain ⟨hneg, δ', -, hs⟩ := exists_isStar_covered_double hG hT h𝒟' hT₁ h𝒟₁ hS₁ htop t hD hE
  obtain ⟨h₁, v, h₂⟩ := hcap
  rw [P.top_eq] at hDs
  simp only [C.top_eq] at hEs
  have hlast (j : Fin (𝒟₁.arity (P.disc t.1.1) + 1)) (hj : j ∉ range Fin.castSucc) :
      j = Fin.last _ := by
    by_contra h1
    exact hj (Fin.exists_castSucc_eq.2 h1)
  have hstar : IsSignedStar 𝒯 L R V N δ' D E Fin.castSucc (x a.1) _ _ _ G₁ (fun _ => G) (r a.1)
      (Fin.snoc (α := fun _ => Vec) (fun i => r (𝒟₁.chord (P.disc t.1.1) i)) v) (cap a.1)
      (Fin.snoc (α := fun _ => EndOperator) (fun i => cap (𝒟₁.chord (P.disc t.1.1) i)) (cocap a.2))
      (fun i j => cap₀ (𝒟'.chord (C.disc (t.1.2 i)) j)) (P.sign t.1.1)
      (fun i => C.sign (t.1.2 i)) :=
    { hs with
      isSetting := hG.toIsSetting
      isRetraction := hG.isRetraction
      strictMono := Fin.strictMono_castSucc
      isTame := hF₁
      isTame_lower := fun _ => hF
      isCap := ⟨h₁ _, Fin.lastCases (by simpa using h₂) fun i => by simpa using h₁ _,
        fun _ _ => hcap₀ _⟩
      isSigned := ⟨by norm_num, hDs⟩
      isSigned_lower := fun i => ⟨by norm_num, by simpa using hEs i⟩ }
  refine (congrArg _ ?_).mp (hstar.isNeckDirection_covered_of_letters
    (z := fun b => b.elim (flip (x a.2)) y) (op := fun b => b.elim (cocap a.2) cap₀)
      (l := Sum.elim (fun _ => none) fun j => some (𝒟'.chord (C.disc (t.1.2 j.1)) j.2))
        (e := Fin.snoc (fun i => some (e i)) none) (v := Fin.snoc (fun i => FreeMonoid.map some
          (.ofList (List.ofFn (𝒟'.chord (C.disc (t.1.2 i)))))) (.of none)) hF hT hTG
            (fun s b _ hb => ?_) hS' (fun i hi => ?_) hmatch ?_ ?_
              (prod_snoc_eq (prod_ofList_eq t.2.1)) (fun i => ?_) ?_ (hS ▸ hA) (hS ▸ hκ) ?_)
  · simp [coveredSign]
  · rw [eq_neg_of_add_eq_zero_right (hb hS')]
    exact .refl _
  · obtain rfl := hlast i hi
    simpa using hneg
  · rintro (⟨j, hj⟩ | j)
    · obtain rfl := hlast j hj
      simp [starEnds]
    · rfl
  · rintro (⟨j, hj⟩ | j)
    · obtain rfl := hlast j hj
      simp
    · rfl
  · rw [Fin.snoc_castSucc (α := fun _ => FreeMonoid (Option Y)), ← FreeMonoid.ofList_map,
      List.map_ofFn]
    rfl
  · rintro ⟨j, hj⟩
    obtain rfl := hlast j hj
    exact Fin.snoc_last (α := fun _ => FreeMonoid (Option Y)) _ _
  · simpa only [snoc_eq_elim y, snoc_eq_elim cap₀, hS] using hdir

end KnotContact.DiscKind.Count

end
