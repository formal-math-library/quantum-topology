/-
The directions of the necks of buildings of counted discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.KindStars
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.StarOrder
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.WordLetters
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NeckDirection

/-!
# The directions of the necks of counted discs

The ends of the spaces of counted discs are buildings of rigid discs.  When the signs of the discs
near a building direct a rule, its necks get longer in the direction of the sign with which the
building is counted if one disc hangs at a puncture, and in the opposite direction if discs hang at
all punctures.

## Main results

* `KnotContact.DiscKind.Count.isNeckDirection_hanging`: buildings with one disc hanging.
* `KnotContact.DiscKind.Count.isNeckDirection_covered`: buildings with discs at all punctures.

Role: lemma.
-/

open Set Filter Topology UpperHalfPlane

noncomputable section

namespace KnotContact

open Compactness Gluing

/-- The punctures of a building in their order, when its letters are given. -/
theorem Gluing.exists_order_of_eq {Y : Type} {ι : Type*} [Finite ι] {k K : ℕ} {k' n' : ι → ℕ}
    {E : ∀ i, MarkedDisc (k' i) (n' i)} {p : ι → Fin k} (hp : p.Injective)
    (hE : ∀ i, StrictMono (E i).point) {l : StarIndex p k' → Y} {e : Fin K → Y}
    {v : Fin k → FreeMonoid Y} (hw : (List.ofFn v).prod = .ofList (List.ofFn e))
    (hv : ∀ i, v (p i) = .ofList (List.ofFn fun x => l (.inr ⟨i, x⟩)))
    (hv' : ∀ i, v i.1 = .of (l (.inl i))) :
    ∃ j : Fin K ≃ StarIndex p k', (∀ x y, x < y → source p k' (j x) < source p k' (j y) ∨
      source p k' (j x) = source p k' (j y) ∧ starPoint p E (j x) < starPoint p E (j y)) ∧
        ∀ i, e i = l (j i) := by
  obtain ⟨K₀, j, hj, hprod⟩ := exists_order (k' := k') (E := E) hp hE
  have h1 : List.ofFn e = List.ofFn fun i => l (j i) := by
    refine FreeMonoid.ofList.injective ?_
    rw [← hw, ← prod_ofFn_of]
    exact (hprod (fun i => .of (l i)) v (fun i => (hv i).trans (prod_ofFn_of _).symm) hv').symm
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj (List.ofFn_inj'.1 h1)
  exact ⟨j, hj, congrFun (eq_of_heq h2)⟩

/-- The letters of a word with another word put in at a letter. -/
theorem prod_update_eq {Y : Type} {k k' K : ℕ} {α : Fin (k + 1) → Multiplicative (ℤ × ℤ)}
    {α' : Fin (k' + 1) → Multiplicative (ℤ × ℤ)} {β : Fin (K + 1) → Multiplicative (ℤ × ℤ)}
    {l : Fin k → Y} {i₀ : Fin k} {l' : Fin k' → Y} {e : Fin K → Y}
    (h : substWord α (Function.update (fun i => chordLetter (l i)) i₀ (alternatingWord α' l')) =
      alternatingWord β e) :
    (List.ofFn (Function.update (fun i => .of (l i)) i₀ (.ofList (List.ofFn l')))).prod =
      FreeMonoid.ofList (List.ofFn e) := by
  have h1 := congrArg Monoid.Coprod.snd h
  rw [snd_substWord, snd_alternatingWord, prod_ofFn_of] at h1
  rw [← h1]
  refine congrArg (fun v => (List.ofFn v).prod) (funext fun i => ?_)
  obtain rfl | hi := eq_or_ne i i₀
  · rw [Function.update_self, Function.update_self, snd_alternatingWord, prod_ofFn_of]
  · rw [Function.update_of_ne hi, Function.update_of_ne hi]
    exact (Monoid.Coprod.snd_apply_inr _).symm

/-- The letters of a word with other words put in at all letters. -/
theorem prod_ofList_eq {Y : Type} {k K : ℕ} {k' : Fin k → ℕ}
    {α : Fin (k + 1) → Multiplicative (ℤ × ℤ)} {α' : ∀ i, Fin (k' i + 1) → Multiplicative (ℤ × ℤ)}
    {β : Fin (K + 1) → Multiplicative (ℤ × ℤ)} {l : ∀ i, Fin (k' i) → Y} {e : Fin K → Y}
    (h : substWord α (fun i => alternatingWord (α' i) (l i)) = alternatingWord β e) :
    (List.ofFn fun i => FreeMonoid.ofList (List.ofFn (l i))).prod = .ofList (List.ofFn e) := by
  have h1 := congrArg Monoid.Coprod.snd h
  simpa only [snd_substWord, snd_alternatingWord, prod_ofFn_of] using h1

/-- A building with one disc hanging, for one index or another. -/
theorem Gluing.IsNeckDirection.congr_unique {ι ι' : Type*} [Unique ι] [Unique ι']
    {N : Phase → Phase} {k k' n n' : ℕ} {D : MarkedDisc k n} {E : MarkedDisc k' n'} {p : Fin k}
    {S₀ S₁ : Subgroup ℝˣ} {A : Set HalfMap} {κ : HalfMap → (ℍ → Phase) → ℤ} {σ : ℤ}
    (h : IsNeckDirection N D (fun _ : ι => E) (fun _ => p) S₀ S₁ A κ σ) :
    IsNeckDirection N D (fun _ : ι' => E) (fun _ => p) S₀ S₁ A κ σ := by
  filter_upwards [h] with ρ h
  filter_upwards [h] with ε h γ t R a b c a' b' r hγ hγA hcr hn hv
  obtain ⟨α, β, χ, α', β', h₀, h₁, h2, h3⟩ := hv
  exact h γ t R a b c (fun _ => a' default) (fun _ => b' default) r hγ hγA hcr
    ⟨hn.inv_lt, hn.eq_zero, hn.add_eq_zero, hn.isNormal, fun _ => hn.lt_neg_inv _,
      fun _ => hn.abs_lt _, fun _ => hn.isNormal_lower _⟩
    ⟨α, β, χ, fun _ => α' default, fun _ => β' default, h₀, h₁, h2, fun _ => h3 _⟩

variable {ν : Type*} {k K k' n : ℕ} {D : MarkedDisc k n} {E : MarkedDisc k' 3} {i₀ : Fin k} {c : ν}
  {𝒯 : Set Target} {L : Set Phase} {R δ : ℝ} {V : Cylinders ν} {N : Phase → Phase} {T : ℝ → Target}
  {F G : FramedTarget} {T₀ : Target} {r : Vec} {r' : Fin k → Vec} {C₀ : EndOperator} {σD σE : ℤˣ}
  {S₀ S₁ : Subgroup ℝˣ} {A : Set HalfMap} {κ : HalfMap → (ℍ → Phase) → ℤ}

/-- **The direction of the neck of a building with one disc hanging**, by the letters of its discs.
The letters have ends `z` and operators `op`, and the maps have the letters `e` of the building. -/
theorem IsSignedStar.isNeckDirection_of_letters {Z : Type} {z : Z → ν} {op : Z → EndOperator}
    {l : Fin k → Z} {l' : Fin k' → Z} {e : Fin K → Z}
    (h : IsSignedStar 𝒯 L R V N δ D (fun _ : Fin 1 => E) (fun _ => i₀) c (fun i => z (l i))
      (fun _ i => z (l' i)) T F (fun _ => G) r r' C₀ (fun i => op (l i)) (fun _ i => op (l' i)) σD
      fun _ => σE)
    (hF : F.IsTame L ∧ F.SpansVelocities L) (hT₀ : T₀ ∈ 𝒯) (hT₀F : EqOn T₀.acs F.acs punctured)
    (hT : ∀ s b : ℝ, (S₀ = ⊥ → b = 0) → (S₁ = ⊥ → b + s = 0) →
      (T s).IsSame (T₀.scale (Real.exp (-b))))
    (hS₀ : S₀ = ⊥ ∧ n = 2 ∨ S₀ ≠ ⊥ ∧ n = 3 ∧ F.IsConic L)
    (hlow : (∀ s > 0, ∀ y : Phase, y.2 ≠ 0 → F.MatchesAt L G s y) ∨
      S₀ = ⊥ ∧ (∀ i, 0 < V.action (z (l' i))) ∧
        ∃ M > 0, ∀ s > 0, ∀ y : Phase, y.2 ≠ 0 → ‖y.2‖ < M → F.MatchesAt L G s y)
    (hw : (List.ofFn (Function.update (fun i => .of (l i)) i₀ (.ofList (List.ofFn l')))).prod =
      FreeMonoid.ofList (List.ofFn e))
    (hA : HasSlices (S₀ ⊓ S₁) A) (hκ : IsDirection (S₀ ⊓ S₁) A κ)
    (hdir : F.Directs (S₀ ⊓ S₁) A (fun x u => IsEndDisc T₀ L R V x c (fun i => z (e i)) u) r n C₀
      (fun i => op (e i)) κ) :
    IsNeckDirection N D (fun _ : Unit => E) (fun _ => i₀) S₀ S₁ A κ
      ((-1) ^ (∑ i with i < i₀, (op (l i)).index) * (σD * σE) : ℤˣ) := by
  let f : StarIndex (fun _ : Fin 1 => i₀) (fun _ => k') → Z :=
    Sum.elim (fun j => l j) fun j => l' j.2
  obtain ⟨j, hj, he⟩ := exists_order_of_eq h.injective (fun i => (h.isSpread_lower i).2) (l := f)
    hw (fun _ => Function.update_self ..) fun i =>
      Function.update_of_ne (fun h1 => i.2 ⟨0, h1.symm⟩) ..
  refine (h.isNeckDirection_hanging (j := j) hF hT₀ hT₀F hT hj hS₀ hlow hA hκ ?_).congr_unique
  convert hdir using 2
  · refine funext fun u => ?_
    congr 2
    refine funext fun i => ?_
    rw [he]
    rcases j i <;> rfl
  · rename_i i
    rw [he]
    rcases j i <;> rfl

/-- **The direction of the necks of a building with discs at all letters**, by the letters of its
discs.  The letters have ends `z` and operators `op`, and the maps have the letters `e` of the
building. -/
theorem IsSignedStar.isNeckDirection_covered_of_letters {m : ℕ} {k' : Fin m → ℕ}
    {D : MarkedDisc k 3} {E : ∀ i, MarkedDisc (k' i) 2} {p : Fin m → Fin k} {e₀ : Fin k → ν}
    {e₁ : ∀ i, Fin (k' i) → ν} {C : Fin k → EndOperator} {C' : ∀ i, Fin (k' i) → EndOperator}
    {σE : Fin m → ℤˣ} {Z : Type} {z : Z → ν} {op : Z → EndOperator} {l : StarIndex p k' → Z}
    {e : Fin K → Z} {v : Fin k → FreeMonoid Z}
    (h : IsSignedStar 𝒯 L R V N δ D E p c e₀ e₁ T G (fun _ => F) r r' C₀ C C' σD σE)
    (hF : F.IsTame L ∧ F.SpansVelocities L) (hT₀ : T₀ ∈ 𝒯) (hT₀F : EqOn T₀.acs F.acs punctured)
    (hT : ∀ s b : ℝ, (S₀ = ⊥ → b = 0) → (S₁ = ⊥ → b + s = 0) →
      (T s).IsSame (T₀.scale (Real.exp (-b))))
    (hS₁ : S₁ = ⊥) (hp : ∀ i ∉ range p, V.action (e₀ i) < 0)
    (hup : ∃ M, ∀ s > 0, ∀ y : Phase, M < ‖y.2‖ → F.MatchesAt L G s y)
    (hl : ∀ j, starEnds p e₀ e₁ j = z (l j))
    (hop : ∀ j, Sum.elim (fun i : {i // i ∉ range p} => C i) (fun y => C' y.1 y.2) j = op (l j))
    (hw : (List.ofFn v).prod = .ofList (List.ofFn e))
    (hv : ∀ i, v (p i) = .ofList (List.ofFn fun x => l (.inr ⟨i, x⟩)))
    (hv' : ∀ i, v i.1 = .of (l (.inl i))) (hA : HasSlices ⊥ A) (hκ : IsDirection ⊥ A κ)
    (hdir : F.Directs ⊥ A (fun x u => IsEndDisc T₀ L R V x c (fun i => z (e i)) u) r 2 C₀
      (fun i => op (e i)) κ) :
    IsNeckDirection N D E p S₀ S₁ A κ (-(σD * ∏ i, σE i) : ℤˣ) := by
  obtain ⟨j, hj, he⟩ := exists_order_of_eq h.injective (fun i => (h.isSpread_lower i).2) hw hv hv'
  exact h.isNeckDirection_covered (j := j) hF hT₀ hT₀F hT hj hS₁ hp hup (fun _ => rfl) hA hκ
    (by simpa only [he, ← hl, ← hop] using hdir)

namespace DiscKind.Count

variable {K : SpaceKnot} {q : Space} {S : LinkCoordinates K q} {ι : Type} {𝒯 : Set Target}
  {T : Target} {L : Set Phase} {R δ : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord}
  {N : Phase → Phase} {κ₀ : ℤ →+ ℤ} {X Y : Type} {𝒟 : DiscKind X Y} {x : X → ι} {y : Y → ι} {a : X}
  {k n : ℕ} {β : Fin (k + 1) → Multiplicative (ℤ × ℤ)} {e : Fin k → Y} {m : ℤ}
  {κ : HalfMap → (ℍ → Phase) → ℤ} {G : FramedTarget} {r : X → Vec} {cap : X → EndOperator}
  {cap₀ : Y → EndOperator}

/-- **The neck of a building with one disc hanging** gets longer in the direction of the sign of the
building. -/
theorem isNeckDirection_hanging {C : 𝒟.Count} (hG : IsGluingSetting 𝒯 L R V N δ) (hT : T ∈ 𝒯)
    (h𝒟 : 𝒟.IsRealised id T L R V F κ₀ x y) {T₀ : Target} (hT₀ : T₀ ∈ 𝒯) {𝒟₀ : DiscKind Y Y}
    (h𝒟₀ : 𝒟₀.IsRealised id T₀ L R V F κ₀ y y) (hS₀ : 𝒟₀.scalings = Units.posSubgroup ℝ)
    (hlow : 𝒟.scalings = Units.posSubgroup ℝ ∧ T.IsSame T₀ ∨ 𝒟.scalings = ⊥ ∧ ∃ r > 0,
      ∀ z ∈ punctured, ‖z.2‖ ≤ r → T.acs z = T₀.acs z ∧ T.weight z = T₀.weight z)
    {C₀ : 𝒟₀.Count} (t : C.Hanging C₀ a (alternatingWord β e) m)
    {D : MarkedDisc (𝒟.arity (C.disc t.1.1)) n} (hD : 𝒟.IsMarked id 𝒯 T L R V N x y _ D)
    {E : MarkedDisc (𝒟₀.arity (C₀.disc t.1.2.2)) 3} (hE : 𝒟₀.IsMarked id 𝒯 T₀ L R V N y y _ E)
    {G₀ : FramedTarget} {r₀ : Y → Vec} {deg : Y → ℕ} (hF : G.IsTame L ∧ G.SpansVelocities L)
    (hF₀ : G₀.IsTame L ∧ G₀.SpansVelocities L) (hTG : EqOn T.acs G.acs punctured)
    (hconic : 𝒟.scalings ≠ ⊥ → G.IsConic L)
    (hmatch : (∀ s > 0, ∀ y : Phase, y.2 ≠ 0 → G.MatchesAt L G₀ s y) ∨ 𝒟.scalings = ⊥ ∧
      ∃ M > 0, ∀ s > 0, ∀ y : Phase, y.2 ≠ 0 → ‖y.2‖ < M → G.MatchesAt L G₀ s y)
    (hcap : (cap a).IsCap (r a)) (hcap₀ : ∀ b, (cap₀ b).IsCap (r₀ b))
    (hdeg : ∀ b, (-1 : ℤˣ) ^ (cap₀ b).index = (-1) ^ deg b)
    (hDs : D.IsSigned G (r (𝒟.top (C.disc t.1.1))) (cap (𝒟.top (C.disc t.1.1)))
      (fun i => cap₀ (𝒟.chord (C.disc t.1.1) i)) (C.sign t.1.1))
    (hEs : E.IsSigned G₀ (r₀ (𝒟₀.top (C₀.disc t.1.2.2))) (cap₀ (𝒟₀.top (C₀.disc t.1.2.2)))
      (fun i => cap₀ (𝒟₀.chord (C₀.disc t.1.2.2) i)) (C₀.sign t.1.2.2))
    (hA : HasSlices 𝒟.scalings (𝒟.maps a (alternatingWord β e) m))
    (hκ : IsDirection 𝒟.scalings (𝒟.maps a (alternatingWord β e) m) κ)
    (hdir : G.Directs 𝒟.scalings (𝒟.maps a (alternatingWord β e) m)
      (fun b u => IsEndDisc T L R V b (x a) (fun i => y (e i)) u) (r a) n (cap a)
      (fun i => cap₀ (e i)) κ) :
    IsNeckDirection N D (fun _ : Unit => E) (fun _ => t.1.2.1) 𝒟.scalings 𝒟₀.scalings
      (𝒟.maps a (alternatingWord β e) m) κ (hangingSign deg t) := by
  obtain ⟨δ', -, hs⟩ := exists_isStar_hanging hG hT h𝒟 hT₀ h𝒟₀ hS₀ hlow t hD hE (Fin 1)
  rw [C.top_eq] at hDs
  rw [C₀.top_eq] at hEs
  have hn : 𝒟.scalings = ⊥ ∧ n = 2 ∨ 𝒟.scalings ≠ ⊥ ∧ n = 3 ∧ G.IsConic L := by
    refine hD.card.imp_right fun ⟨h1, h2⟩ => ?_
    have h3 : 𝒟.scalings ≠ ⊥ := h1 ▸ posSubgroup_ne_bot
    exact ⟨h3, h2, hconic h3⟩
  have hstar : IsSignedStar 𝒯 L R V N δ' D (fun _ : Fin 1 => E) (fun _ => t.1.2.1) (x a) _ _ _ G
      (fun _ => G₀) (r a) (fun i => r₀ (𝒟.chord (C.disc t.1.1) i)) (cap a)
      (fun i => cap₀ (𝒟.chord (C.disc t.1.1) i)) (fun _ i => cap₀ (𝒟₀.chord (C₀.disc t.1.2.2) i))
      (C.sign t.1.1) (fun _ => C₀.sign t.1.2.2) :=
    { hs with
      isSetting := hG.toIsSetting
      isRetraction := hG.isRetraction
      strictMono := Subsingleton.strictMono _
      isTame := hF
      isTame_lower := fun _ => hF₀
      isCap := ⟨hcap, fun _ => hcap₀ _, fun _ _ => ⟨_, hcap₀ _⟩⟩
      isSigned := ⟨by omega, hDs⟩
      isSigned_lower := fun _ => ⟨by norm_num, hEs⟩ }
  have hS : 𝒟.scalings ⊓ 𝒟₀.scalings = 𝒟.scalings := by
    rw [hS₀]
    exact hlow.elim (fun h1 => by rw [h1.1, inf_idem]) fun h1 => by rw [h1.1, bot_inf_eq]
  refine (congrArg _ ?_).mp (hstar.isNeckDirection_of_letters (z := y) (op := cap₀) hF hT hTG
    (fun s b hb _ => h𝒟.hasScalings.isSame_scale_exp hb) hn
      (hmatch.imp_right fun h => ⟨h.1, fun _ => h𝒟.action_pos.2 _, h.2⟩) (prod_update_eq t.2.1)
        (hS.symm ▸ hA) (hS.symm ▸ hκ) (by simpa only [hS] using hdir))
  simp only [← Finset.prod_pow_eq_pow_sum, hdeg, hangingSign]
  push_cast
  ring

/-- **The necks of a building with discs at all punctures** get longer in the direction opposite to
the sign of the building. -/
theorem isNeckDirection_covered {C : 𝒟.Count} (hG : IsGluingSetting 𝒯 L R V N δ) (hT : T ∈ 𝒯)
    (h𝒟 : 𝒟.IsRealised id T L R V F κ₀ x y) (hS : 𝒟.scalings = ⊥) {T₁ : Target} (hT₁ : T₁ ∈ 𝒯)
    {back : HalfMap → HalfMap} {𝒟₁ : DiscKind X X} (h𝒟₁ : 𝒟₁.IsRealised back T₁ L R V F κ₀ x x)
    (hS₁ : 𝒟₁.scalings = Units.posSubgroup ℝ)
    (htop : ∃ r, ∀ z ∈ punctured, r ≤ ‖z.2‖ → T.acs z = T₁.acs z ∧ T.weight z = T₁.weight z)
    {C₁ : 𝒟₁.Count} (t : C₁.Covered C a (alternatingWord β e) m)
    {D : MarkedDisc (𝒟₁.arity (C₁.disc t.1.1)) 3} (hD : 𝒟₁.IsMarked back 𝒯 T₁ L R V N x x _ D)
    {E : ∀ i, MarkedDisc (𝒟.arity (C.disc (t.1.2 i))) 2}
    (hE : ∀ i, 𝒟.IsMarked id 𝒯 T L R V N x y _ (E i)) {G₁ : FramedTarget}
    (hF : G.IsTame L ∧ G.SpansVelocities L) (hF₁ : G₁.IsTame L ∧ G₁.SpansVelocities L)
    (hTG : EqOn T.acs G.acs punctured)
    (hmatch : ∃ M, ∀ s > 0, ∀ y : Phase, M < ‖y.2‖ → G.MatchesAt L G₁ s y)
    (hcap : ∀ a, (cap a).IsCap (r a)) (hcap₀ : ∀ b, ∃ v, (cap₀ b).IsCap v)
    (hDs : D.IsSigned G₁ (r (𝒟₁.top (C₁.disc t.1.1))) (cap (𝒟₁.top (C₁.disc t.1.1)))
      (fun i => cap (𝒟₁.chord (C₁.disc t.1.1) i)) (C₁.sign t.1.1))
    (hEs : ∀ i, (E i).IsSigned G (r (𝒟.top (C.disc (t.1.2 i)))) (cap (𝒟.top (C.disc (t.1.2 i))))
      (fun j => cap₀ (𝒟.chord (C.disc (t.1.2 i)) j)) (C.sign (t.1.2 i)))
    (hA : HasSlices 𝒟.scalings (𝒟.maps a (alternatingWord β e) m))
    (hκ : IsDirection 𝒟.scalings (𝒟.maps a (alternatingWord β e) m) κ)
    (hdir : G.Directs 𝒟.scalings (𝒟.maps a (alternatingWord β e) m)
      (fun b u => IsEndDisc T L R V b (x a) (fun i => y (e i)) u) (r a) 2 (cap a)
      (fun i => cap₀ (e i)) κ) :
    IsNeckDirection N D E id 𝒟₁.scalings 𝒟.scalings (𝒟.maps a (alternatingWord β e) m) κ
      (-coveredSign t) := by
  obtain ⟨δ', -, hs⟩ := exists_isStar_covered hG hT h𝒟 hT₁ h𝒟₁ hS₁ htop t hD hE
  rw [C₁.top_eq] at hDs
  simp only [C.top_eq] at hEs
  have hstar : IsSignedStar 𝒯 L R V N δ' D E id (x a) _ _ _ G₁ (fun _ => G) (r a)
      (fun i => r (𝒟₁.chord (C₁.disc t.1.1) i)) (cap a)
      (fun i => cap (𝒟₁.chord (C₁.disc t.1.1) i))
      (fun i j => cap₀ (𝒟.chord (C.disc (t.1.2 i)) j)) (C₁.sign t.1.1)
      (fun i => C.sign (t.1.2 i)) :=
    { hs with
      isSetting := hG.toIsSetting
      isRetraction := hG.isRetraction
      strictMono := strictMono_id
      isTame := hF₁
      isTame_lower := fun _ => hF
      isCap := ⟨hcap _, fun _ => hcap _, fun _ _ => hcap₀ _⟩
      isSigned := ⟨by norm_num, hDs⟩
      isSigned_lower := fun i => ⟨by norm_num, hEs i⟩ }
  refine (congrArg _ ?_).mp (hstar.isNeckDirection_covered_of_letters (z := y) (op := cap₀)
    (l := fun j => j.elim (fun j => (j.2 ⟨j, rfl⟩).elim) fun j => 𝒟.chord (C.disc (t.1.2 j.1)) j.2)
      (v := fun i => .ofList (List.ofFn (𝒟.chord (C.disc (t.1.2 i))))) hF hT hTG
        (fun s b _ hb => ?_) hS (fun i hi => (hi ⟨i, rfl⟩).elim) hmatch ?_ ?_ ?_ (fun _ => rfl)
          (fun i => (i.2 ⟨i, rfl⟩).elim) (hS ▸ hA) (hS ▸ hκ) (hS ▸ hdir))
  · simp [coveredSign]
  · rw [eq_neg_of_add_eq_zero_right (hb hS)]
    exact .refl _
  · rintro (j | j)
    exacts [(j.2 ⟨j, rfl⟩).elim, rfl]
  · rintro (j | j)
    exacts [(j.2 ⟨j, rfl⟩).elim, rfl]
  · exact prod_ofList_eq t.2.1

end DiscKind.Count

end KnotContact

end
