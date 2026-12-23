import Canon.Lemmas.LatticeConjectures.Modular.ChannelRoot
import Canon.Lemmas.LatticeConjectures.Modular.KirbyColour
import Canon.Lemmas.LatticeConjectures.Modular.Mirror
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.ChannelCollapse
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetChannel
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetProduct

/-!
# Two nets of one curve on the network

The projections of two layers of one curve to channels at the points of an edge are complete, as
the crossings are unitary and the fusions complete. So the product of two nets of the curve is
the sum over its channels, which are the fusion rules.

## Main results

* `LatticeConjectures.Modular.sum_netChannel_comp_adjointHom`: completeness on an edge.
* `LatticeConjectures.Modular.netOperator_mul_eq_sum_channels`: the product on the network.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB Functor.LaxMonoidal
  Functor.OplaxMonoidal

universe u w

namespace LatticeConjectures.Modular

section Word

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type w}

/-- The adjoint of morphisms at the points is taken point by point. -/
theorem adjointHom_mapWord {obj obj' : α → T.Obj} (g : ∀ a, obj a ⟶ obj' a) :
    ∀ l : List α, adjointHom (mapWord g l) = mapWord (fun a => adjointHom (g a)) l
  | [] => adjointHom_id _
  | a :: l => (adjointHom_tensorHom (g a) (mapWord g l)).trans
      (congrArg (adjointHom (g a) ⊗ₘ ·) (adjointHom_mapWord g l))

variable [BraidedCategory T.Obj]
  (hβ : ∀ X Y : T.Obj, adjointHom (β_ X Y).hom = (β_ X Y).inv)
include hβ

/-- A unitary braiding merges two words unitarily. -/
theorem wordProduct_comp_adjointHom (o₁ o₂ : α → T.Obj) :
    ∀ l : List α, wordProduct o₁ o₂ l ≫ adjointHom (wordProduct o₁ o₂ l) =
      𝟙 (wordObj o₁ l ⊗ wordObj o₂ l)
  | [] => by
    change (λ_ (𝟙_ T.Obj)).hom ≫ adjointHom (λ_ (𝟙_ T.Obj)).hom = 𝟙 (𝟙_ T.Obj ⊗ 𝟙_ T.Obj)
    exact (congrArg (_ ≫ ·) (adjointHom_leftUnitor _)).trans (Iso.hom_inv_id _)
  | a :: l => by
    have hμ := adjointHom_tensorμ_of_unitary hβ (o₁ a) (wordObj o₁ l) (o₂ a) (wordObj o₂ l)
    change (tensorμ _ _ _ _ ≫ _ ◁ wordProduct o₁ o₂ l) ≫
      adjointHom (tensorμ _ _ _ _ ≫ _ ◁ wordProduct o₁ o₂ l) = _
    rw [adjointHom_comp, adjointHom_whiskerLeft, hμ, Category.assoc,
      ← whiskerLeft_comp_assoc, wordProduct_comp_adjointHom o₁ o₂ l, whiskerLeft_id,
      Category.id_comp, tensorμ_tensorδ]
    rfl

/-- The channels of a word are complete. -/
theorem sum_wordChannel_comp_adjointHom [Fintype α] [DecidableEq α] {s t : M}
    (k₀ : Σ u, T.V t s u) (dir : α → Bool) {l : List α} (hl : l.Nodup) :
    ∑ ch ∈ Fintype.piFinset (fun a => if a ∈ l then Finset.univ else {k₀}),
        wordChannel ch dir l ≫ adjointHom (wordChannel ch dir l) =
      𝟙 (wordObj (fun a => pointObj T (s, dir a)) l ⊗
          wordObj (fun a => pointObj T (t, dir a)) l) := by
  have h := mapWord_sum (fun a (k : Σ u, T.V t s u) =>
    pointChannel k (dir a) ≫ adjointHom (pointChannel k (dir a))) (fun _ => k₀) hl
  simp only [sum_pointChannel_comp_adjointHom hβ, mapWord_id] at h
  simp only [wordChannel, adjointHom_comp, adjointHom_mapWord, Category.assoc]
  rw [← Preadditive.comp_sum]
  simp only [← Category.assoc (mapWord _ l), ← Preadditive.sum_comp, mapWord_comp, ← h,
    Category.id_comp]
  exact wordProduct_comp_adjointHom hβ _ _ l

omit hβ in
/-- Projections to channels that agree on a word are equal, with their targets. -/
theorem mapWord_channel_congr {s t : M} {ch ch' : α → Σ u, T.V t s u} (dir : α → Bool) :
    ∀ {l : List α}, (∀ a ∈ l, ch a = ch' a) →
      (⟨_, mapWord (obj' := fun a => pointObj T ((ch a).1, dir a))
          (fun a => pointChannel (ch a) (dir a)) l⟩ :
        Σ Y : T.Obj, wordObj (fun a => pointObj T (s, dir a) ⊗ pointObj T (t, dir a)) l ⟶ Y) =
      ⟨_, mapWord (obj' := fun a => pointObj T ((ch' a).1, dir a))
          (fun a => pointChannel (ch' a) (dir a)) l⟩
  | [], _ => rfl
  | a :: l, h =>
    congrArg₂ (fun (k : Σ u, T.V t s u) (q : Σ Y : T.Obj, wordObj _ l ⟶ Y) =>
        (⟨_, pointChannel k (dir a) ⊗ₘ q.2⟩ : Σ Y : T.Obj, wordObj _ (a :: l) ⟶ Y))
      (h a List.mem_cons_self)
      (mapWord_channel_congr dir fun b hb => h b (List.mem_cons_of_mem a hb))

end Word

/-- A sum over the choices at the points of two disjoint sets is the double sum. -/
theorem sum_piFinset_or {α κ R : Type*} [Fintype α] [DecidableEq α] [Fintype κ]
    [AddCommMonoid R] (k₀ : κ) (p q : α → Prop) [DecidablePred p] [DecidablePred q]
    (hpq : ∀ a, p a → ¬q a) (φ : (α → κ) → R) :
    ∑ c ∈ Fintype.piFinset (fun a => if p a ∨ q a then Finset.univ else {k₀}), φ c =
      ∑ c₁ ∈ Fintype.piFinset (fun a => if p a then Finset.univ else {k₀}),
        ∑ c₂ ∈ Fintype.piFinset (fun a => if q a then Finset.univ else {k₀}),
          φ fun a => if p a then c₁ a else c₂ a := by
  rw [← Finset.sum_product']
  refine (Finset.sum_nbij' (M := R) (fun c => fun a => if p a then c.1 a else c.2 a)
    (fun c => (fun a => if p a then c a else k₀, fun a => if q a then c a else k₀))
    ?_ ?_ ?_ ?_ fun _ _ => rfl).symm
  · intro c hc
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hc
    refine Fintype.mem_piFinset.2 fun a => ?_
    have h₁ := hc.1 a
    have h₂ := hc.2 a
    split_ifs at h₁ h₂ ⊢ <;> simp_all
  · intro c _
    simp only [Finset.mem_product, Fintype.mem_piFinset]
    constructor <;> intro a <;> split_ifs <;> simp
  · intro c hc
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hc
    refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
    · have h₁ := hc.1 a
      split_ifs at h₁ ⊢ <;> simp_all
    · have h₂ := hc.2 a
      by_cases hq : q a
      · simp [hq, show ¬p a from fun hp => hpq a hp hq]
      · simp_all
  · intro c hc
    funext a
    have h := Fintype.mem_piFinset.1 hc a
    split_ifs at h ⊢ <;> simp_all

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {act : P → Bool} {M : Type u} [Fintype M] [DecidableEq M]
  {T : FusionTheory M} {B : T.Braiding} {s t : M}

/-- The projection of an edge depends only on the channels at its points. -/
theorem netChannel_congr {dir : E → D} (e : E)
    {ch ch' : Γ.SidePoint L.mid L.corner → Σ u, T.V t s u}
    (h : ∀ top, ∀ x ∈ bundleWord L act dir e top, ch x = ch' x) :
    letI := B.braidedCategory
    (⟨_, netChannel L act dir B ch e⟩ :
      Σ Y : T.Obj, netBundle L act dir T (fun _ => s) e ⊗ netBundle L act dir T (fun _ => t) e ⟶
          Y) =
      ⟨_, netChannel L act dir B ch' e⟩ := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  exact congrArg₂ (fun (q₀ : Σ Y : T.Obj, wordObj (fun x => pointObj T (s, isExit L x) ⊗
      pointObj T (t, isExit L x)) (bundleWord L act dir e false) ⟶ Y)
    (q₁ : Σ Y : T.Obj, wordObj (fun x => pointObj T (s, isExit L x) ⊗
      pointObj T (t, isExit L x)) (bundleWord L act dir e true) ⟶ Y) =>
    (⟨(tensor T.Obj).obj (q₀.1, q₁.1), μ (tensor T.Obj) _ _ ≫ (tensor T.Obj).map
      (X := (_ ⊗ _, _ ⊗ _)) (Y := (q₀.1, q₁.1))
      (@wordProduct _ T.Obj _ _ (reverseBraiding T.Obj) _ _ _ ≫ q₀.2, wordProduct _ _ _ ≫ q₁.2)⟩ :
      Σ Y : T.Obj, netBundle L act dir T (fun _ => s) e ⊗
        netBundle L act dir T (fun _ => t) e ⟶ Y))
    (@mapWord_channel_congr M _ _ T _ (reverseBraiding T.Obj) s t ch ch' (isExit L) _ (h false))
    (mapWord_channel_congr (isExit L) (h true))

/-- The channels on an edge are complete. -/
theorem sum_netChannel_comp_adjointHom {dir : E → D} (e : E) (k₀ : Σ u, T.V t s u)
    (S : Finset (Γ.SidePoint L.mid L.corner → Σ u, T.V t s u))
    (hS : ∀ ch, ch ∈ S ↔ ∀ x, (¬∃ top, x ∈ bundleWord L act dir e top) → ch x = k₀) :
    letI := B.braidedCategory
    ∑ ch ∈ S, netChannel L act dir B ch e ≫ adjointHom (netChannel L act dir B ch e) =
      𝟙 (netBundle L act dir T (fun _ => s) e ⊗ netBundle L act dir T (fun _ => t) e) := by
  classical
  let _ : BraidedCategory T.Obj := B.braidedCategory
  set w := bundleWord L act dir e with hw
  have hS' : S = Fintype.piFinset
      (fun x => if x ∈ w false ∨ x ∈ w true then Finset.univ else {k₀}) := by
    ext ch
    rw [hS, Fintype.mem_piFinset]
    refine forall_congr' fun x => ?_
    rw [Bool.exists_bool]
    by_cases h : x ∈ w false ∨ x ∈ w true <;> simp [h]
  have hdisj : ∀ x, x ∈ w false → ¬x ∈ w true := fun x h h' =>
    Bool.noConfusion ((mem_bundleWord.1 h).1.2.2.symm.trans (mem_bundleWord.1 h').1.2.2)
  have hnd : ∀ top, (w top).Nodup := fun top => by
    refine List.Nodup.filter _ ?_
    simp only [edgeWord, sideWord, cond_false, List.nodup_reverse]
    refine (List.nodup_finRange _).map fun i j hij => ?_
    simpa using hij
  let χ₀ : (Γ.SidePoint L.mid L.corner → Σ u, T.V t s u) → _ := fun ch =>
    @wordChannel M _ _ T (reverseBraiding T.Obj) _ s t ch (isExit L) (w false) ≫
      adjointHom (@wordChannel M _ _ T (reverseBraiding T.Obj) _ s t ch (isExit L) (w false))
  let χ₁ : (Γ.SidePoint L.mid L.corner → Σ u, T.V t s u) → _ := fun ch =>
    wordChannel ch (isExit L) (w true) ≫ adjointHom (wordChannel ch (isExit L) (w true))
  have hterm : ∀ ch, netChannel L act dir B ch e ≫ adjointHom (netChannel L act dir B ch e) =
      μ (tensor T.Obj) _ _ ≫ (χ₀ ch ⊗ₘ χ₁ ch) ≫ δ (tensor T.Obj) _ _ := by
    intro ch
    have key : ∀ {X Y Z : T.Obj} (m : X ⟶ Y) (m' : Y ⟶ X) (f : Y ⟶ Z) (g : Y ⟶ Y),
        adjointHom m = m' → f ≫ adjointHom f = g →
          (m ≫ f) ≫ adjointHom (m ≫ f) = m ≫ g ≫ m' := by
      rintro X Y Z m _ f _ rfl rfl
      rw [adjointHom_comp]
      simp only [Category.assoc]
    exact key _ _ _ _ (adjointHom_μ B _ _)
      ((congrArg (_ ≫ ·) (adjointHom_tensorHom _ _)).trans (tensorHom_comp_tensorHom _ _ _ _))
  have hsplit : ∀ c₀ c₁ : Γ.SidePoint L.mid L.corner → Σ u, T.V t s u,
      χ₀ (fun x => if x ∈ w false then c₀ x else c₁ x) = χ₀ c₀ ∧
        χ₁ (fun x => if x ∈ w false then c₀ x else c₁ x) = χ₁ c₁ := by
    intro c₀ c₁
    constructor
    · exact congrArg (fun q : Σ Y : T.Obj, wordObj (fun x => pointObj T (s, isExit L x) ⊗
          pointObj T (t, isExit L x)) (w false) ⟶ Y =>
        (@wordProduct _ T.Obj _ _ (reverseBraiding T.Obj) _ _ _ ≫ q.2) ≫
          adjointHom (@wordProduct _ T.Obj _ _ (reverseBraiding T.Obj) _ _ _ ≫ q.2))
        (@mapWord_channel_congr M _ _ T _ (reverseBraiding T.Obj) s t _ _ (isExit L) (w false)
          fun x hx => if_pos hx)
    · exact congrArg (fun q : Σ Y : T.Obj, wordObj (fun x => pointObj T (s, isExit L x) ⊗
          pointObj T (t, isExit L x)) (w true) ⟶ Y =>
        (wordProduct _ _ _ ≫ q.2) ≫ adjointHom (wordProduct _ _ _ ≫ q.2))
        (mapWord_channel_congr (isExit L) fun x hx => if_neg fun hx' => hdisj x hx' hx)
  rw [Finset.sum_congr rfl fun ch _ => hterm ch, hS']
  refine (sum_piFinset_or k₀ (· ∈ w false) (· ∈ w true) hdisj _).trans ?_
  have key : ∀ {X Y Y' : T.Obj} (m : X ⟶ Y ⊗ Y') (n : Y ⊗ Y' ⟶ X)
      (S₀ S₁ : Finset (Γ.SidePoint L.mid L.corner → Σ u, T.V t s u))
      (f : _ → (Y ⟶ Y)) (g : _ → (Y' ⟶ Y')),
      ∑ c₀ ∈ S₀, ∑ c₁ ∈ S₁, m ≫ (f c₀ ⊗ₘ g c₁) ≫ n =
        m ≫ ((∑ c ∈ S₀, f c) ⊗ₘ (∑ c ∈ S₁, g c)) ≫ n := by
    intro X Y Y' m n S₀ S₁ f g
    simp only [sum_tensor, tensor_sum, Preadditive.comp_sum, Preadditive.sum_comp]
    exact Finset.sum_comm
  refine ((Finset.sum_congr rfl fun c₀ _ => Finset.sum_congr rfl fun c₁ _ => ?_).trans
    (key (μ (tensor T.Obj) _ _) (δ (tensor T.Obj) _ _) _ _ χ₀ χ₁)).trans ?_
  · exact congrArg₂ (fun f g => μ (tensor T.Obj) _ _ ≫ (f ⊗ₘ g) ≫ δ (tensor T.Obj) _ _)
      (hsplit c₀ c₁).1 (hsplit c₀ c₁).2
  · have h₀ := @sum_wordChannel_comp_adjointHom M _ _ T _ (reverseBraiding T.Obj)
        (adjointHom_reverse_braiding B) _ _
      s t k₀ (isExit L) _ (hnd false)
    have h₁ := sum_wordChannel_comp_adjointHom (adjointHom_braiding_hom B) (s := s) (t := t) k₀
      (isExit L) (hnd true)
    refine (congrArg₂ (fun f g => μ (tensor T.Obj) _ _ ≫ (f ⊗ₘ g) ≫ δ (tensor T.Obj) _ _)
      h₀ h₁).trans ?_
    exact ((congrArg (μ (tensor T.Obj) _ _ ≫ ·) ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans
      (Category.id_comp _))).trans (Functor.Monoidal.μ_δ (tensor T.Obj) _ _))

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {b : {dir : E → D // Γ.IsBranching dir}}

/-- **Two nets of one curve.** If at every vertex two layers seen in one channel are the net of
its label and in channels that do not extend along the chords nothing, the product of two nets of
the curve is the sum by the fusion rules. -/
theorem netOperator_mul_eq_sum_channels {p₀ : P} (hact : ∀ q, act q = true ↔ q = p₀)
    (hconst : ∀ r, Γ.IsRoot b.1 r → ∀ (k : Σ u, T.V t s u) A A',
      (((netFamily L act b.1 (fun _ => s) B r (decide (b.1 (Γ.edge r) = r))).comp
          (netFamily L act b.1 (fun _ => t) B r (decide (b.1 (Γ.edge r) = r)))).restrict
        (adjointHom (netChannel L act b.1 B (fun _ => k) _)) (netChannel L act b.1 B (fun _ => k) _)
        (netChannel L act b.1 B (fun _ => k) _)).app A A' =
        (netFamily L act b.1 (fun _ => k.1) B r (decide (b.1 (Γ.edge r) = r))).app A A')
    (hzero : ∀ r, Γ.IsRoot b.1 r → ∀ ch : Γ.SidePoint L.mid L.corner → Σ u, T.V t s u,
      (∀ x, ch (joinPoint x) = ch x) →
      (¬∃ ext : Γ.SidePoint L.mid L.corner → Σ u, T.V t s u,
        ∀ x, Γ.vert x.1 = Γ.vert r → pointCurve L x = p₀ →
          (x.2.1 = false → ext x = ch x) ∧ ext (L.chord x) = ext x ∧
            (x.2.1 = true → ext (joinPoint x) = ext x)) →
      ∀ A A', (((netFamily L act b.1 (fun _ => s) B r (decide (b.1 (Γ.edge r) = r))).comp
          (netFamily L act b.1 (fun _ => t) B r (decide (b.1 (Γ.edge r) = r)))).restrict
        (adjointHom (netChannel L act b.1 B ch _)) (netChannel L act b.1 B ch _)
        (netChannel L act b.1 B ch _)).app A A' = 0) :
    netOperator L act (fun _ => s) B b * netOperator L act (fun _ => t) B b =
      ∑ u, (Fintype.card (T.V s t u) : ℂ) • netOperator L act (fun _ => u) B b := by
  classical
  have hΓ := L.trivalent
  obtain ⟨k₀⟩ : Nonempty (Σ u, T.V t s u) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 := T.sum_card_V_mul_qdim t s
    rw [Finset.sum_eq_zero fun u _ => by
      rw [Fintype.card_eq_zero_iff.2 ⟨fun i => h.false ⟨u, i⟩⟩, Nat.cast_zero, zero_mul]] at h0
    exact (mul_pos (T.qdim_pos t) (T.qdim_pos s)).ne h0
  unfold netOperator
  rw [networkOperator_mul hΓ]
  have key := networkOperator_eq_sum_channels (L := L) (b := b)
    (X := fun e => netBundle L act b.1 T (fun _ => s) e ⊗ netBundle L act b.1 T (fun _ => t) e)
    hact B k₀ Sigma.fst
    (K := fun r => composeKernel (decide (b.1 (Γ.edge r) = r))
      (netKernels L act (fun _ => s) B b r) (netKernels L act (fun _ => t) B b r))
    (fun r => (netFamily L act b.1 (fun _ => s) B r (decide (b.1 (Γ.edge r) = r))).comp
      (netFamily L act b.1 (fun _ => t) B r (decide (b.1 (Γ.edge r) = r))))
    (fun r hr => by
      rw [netKernels_eq_ite L act (fun _ => s) B r, netKernels_eq_ite L act (fun _ => t) B r]
      by_cases ho : b.1 (Γ.edge r) = r
      · simp only [ho, decide_true, if_true, SplitFamily.kernel_mirror_comp]
      · simp only [ho, decide_false, if_false, SplitFamily.kernel_comp])
    (fun e ch => netChannel L act b.1 B ch e) (fun e ch ch' h => netChannel_congr e h)
    (fun e S hS => sum_netChannel_comp_adjointHom e k₀ S hS) hconst hzero
  refine key.trans ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine (Finset.sum_const (netOperator L act (fun _ => u) B b)).trans ?_
  rw [Finset.card_univ, card_V_comm B t s u, ← Nat.cast_smul_eq_nsmul ℂ]
  rfl

end LatticeConjectures.Modular
