import Canon.Lemmas.LatticeConjectures.Modular.ChannelVertex
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.CurveInvariant
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetFusionNetwork

/-!
# Two nets of one curve at a vertex

Two layers of the open vertex of one curve, seen in channels on the three edges, are the sum over
the channels of the points of the corners. A channel that changes along a chord of the vertex
gives nothing, so only channels that extend along the chords are left, and a constant one gives
the open vertex of its label.

## Main results

* `LatticeConjectures.Modular.restrict_netFamily_comp_eq_zero`: channels that do not extend.
* `LatticeConjectures.Modular.restrict_netFamily_comp_const`: a constant channel.
* `LatticeConjectures.Modular.netOperator_mul_eq_sum`: two nets of one curve on the network.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB Functor.LaxMonoidal
  Functor.OplaxMonoidal

universe u

namespace LatticeConjectures.Modular

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P) (act : P → Bool) (dir : E → D)
  {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding) {s t : M}

/-- The two sides of a point have opposite directions. -/
theorem isExit_joinPoint (x : Γ.SidePoint L.mid L.corner) :
    isExit L (joinPoint x) = !isExit L x :=
  congrArg Prod.snd (pointLabel_joinPoint (L := L) (fun _ => ()) x)

/-- The ends of a chord of a vertex have opposite directions. -/
theorem isExit_vertexChord (out : Bool) (x : Γ.SidePoint L.mid L.corner) :
    isExit L (vertexChord L out x) = !isExit L x :=
  congrArg Prod.snd (pointLabel_vertexChord (L := L) (fun _ => ()) out x)

/-- Two layers at a vertex with the channels of a function on the points folded on the corners. -/
noncomputable def layerTerm (r : D) (out : Bool) (e : Γ.SidePoint L.mid L.corner → Σ u, T.V t s u)
    (he : ∀ x, e (joinPoint x) = e x) (A A' : T.Obj) :
    (netBundle L act dir T (fun _ => s) (Γ.edge r) ⊗
        netBundle L act dir T (fun _ => t) (Γ.edge r)) ⊗
        (A ⊗ A') ⟶
      ((netBundle L act dir T (fun _ => s) (Γ.edge (Γ.firstLeg dir r)) ⊗
          netBundle L act dir T (fun _ => t) (Γ.edge (Γ.firstLeg dir r))) ⊗ A) ⊗
        ((netBundle L act dir T (fun _ => s) (Γ.edge (Γ.secondLeg dir r)) ⊗
          netBundle L act dir T (fun _ => t) (Γ.edge (Γ.secondLeg dir r))) ⊗ A') :=
  letI := B.braidedCategory
  ((_ ⊗ _) ◁ openVertex ((λ_ _).inv ≫
        (vertexCups L act dir (fun _ => s) r out ⊗ₘ vertexCups L act dir (fun _ => t) r out) ≫
        vertexShuffle _ _ _ _ _ _ _ _ _ _ _ _)
      (rimTerm B (isExit_joinPoint L) e he (cornerWord L act r out 0))
      (rimTerm B (isExit_joinPoint L) e he (cornerWord L act r out 1))
      (rimTerm B (isExit_joinPoint L) e he (cornerWord L act r out 2)) A A' ≫
    (α_ _ _ _).inv ≫
      (((_ ⊗ _) ◁ δ (tensor T.Obj) _ _ ≫ (α_ _ _ _).hom ≫
          _ ◁ ((α_ _ _ _).inv ≫
            bundleCap (pointLabel_joinPoint (L := L) fun _ => t) B (bundleWord L act dir (Γ.edge r))
                ▷ _ ≫
              (λ_ _).hom) ≫
            bundleCap (pointLabel_joinPoint (L := L) fun _ => s) B
                (bundleWord L act dir (Γ.edge r))) ▷ _) ≫
        (λ_ _).hom) ≫
    (δ (tensor T.Obj) _ _ ▷ A ⊗ₘ δ (tensor T.Obj) _ _ ▷ A')

/-- The open vertex of channels, with the cups of two layers projected to them. -/
noncomputable def channelFamily (r : D) (out : Bool)
    (e : Γ.SidePoint L.mid L.corner → Σ u, T.V t s u) (he : ∀ x, e (joinPoint x) = e x) :
    letI := B.braidedCategory
    SplitFamily ((tensor T.Obj).obj (pointsPair T (channelPoint L e)
        (bundleWord L act dir (Γ.edge r))))
      ((tensor T.Obj).obj
        (pointsPair T (channelPoint L e) (bundleWord L act dir (Γ.edge (Γ.firstLeg dir r)))))
      ((tensor T.Obj).obj
        (pointsPair T (channelPoint L e) (bundleWord L act dir (Γ.edge (Γ.secondLeg dir r))))) :=
  letI := B.braidedCategory
  have h : ∀ x, channelPoint L e (joinPoint x) = opposite (channelPoint L e x) := fun x =>
    Prod.ext (congrArg Sigma.fst (he x)) (isExit_joinPoint L x)
  openFamily B _
    (R := pointsPair T (channelPoint L e)
      fun top => ((bundleWord L act dir (Γ.edge r) top).map joinPoint).reverse)
    (K₀ := pointsPair T (channelPoint L e) (cornerSheet L act r out 0))
    (A := pointsPair T (channelPoint L e) (bundleWord L act dir (Γ.edge (Γ.firstLeg dir r))))
    (K₁ := pointsPair T (channelPoint L e) (cornerSheet L act r out 1))
    (B' := pointsPair T (channelPoint L e) (bundleWord L act dir (Γ.edge (Γ.secondLeg dir r))))
    (K₂ := pointsPair T (channelPoint L e) (cornerSheet L act r out 2))
    (bundleCap h B (bundleWord L act dir (Γ.edge r)))
    ((λ_ (𝟙_ T.Obj)).inv ≫ (wordCups (pointLabel_vertexChord (fun _ => s) out)
          (vertexWord L act dir r out false) ⊗ₘ wordCups (pointLabel_vertexChord (fun _ => t) out)
          (vertexWord L act dir r out false)) ≫
        @wordChannel M _ _ T (reverseBraiding T.Obj) _ _ _ e (isExit L)
            (vertexWord L act dir r out false) ≫ sixSplit _ _ _ _ _ _ _,
      (λ_ (𝟙_ T.Obj)).inv ≫ (wordCups (pointLabel_vertexChord (fun _ => s) out)
          (vertexWord L act dir r out true) ⊗ₘ wordCups (pointLabel_vertexChord (fun _ => t) out)
          (vertexWord L act dir r out true)) ≫
        wordChannel e (isExit L) (vertexWord L act dir r out true) ≫ sixSplit _ _ _ _ _ _ _)
    (rimCap h B (cornerWord L act r out 0)) (rimCap h B (cornerWord L act r out 1))
    (rimCap h B (cornerWord L act r out 2))

variable {L act dir}

/-- The root caps of two layers in channels. -/
theorem netChannel_root (e : E) (f : Γ.SidePoint L.mid L.corner → Σ u, T.V t s u)
    (hf : ∀ x, f (joinPoint x) = f x)
    (h : ∀ x, channelPoint L f (joinPoint x) = opposite (channelPoint L f x)) :
    letI := B.braidedCategory
    let W := bundleWord L act dir e
    let R := fun top => ((W top).map joinPoint).reverse
    adjointHom (netChannel L act dir B f e) ▷ (tensor T.Obj).obj
          (sheetPair L T (fun _ => t) R ⊗ sheetPair L T (fun _ => s) R) ≫
        ((_ ⊗ _) ◁ δ (tensor T.Obj) _ _ ≫ (α_ _ _ _).hom ≫
          _ ◁ ((α_ _ _ _).inv ≫
            bundleCap (pointLabel_joinPoint (L := L) fun _ => t) B W ▷ _ ≫ (λ_ _).hom) ≫
            bundleCap (pointLabel_joinPoint (L := L) fun _ => s) B W) =
      (tensor T.Obj).obj (pointsPair T (channelPoint L f) W) ◁ (tensor T.Obj).map
          (((@BraidedCategory.braiding T.Obj _ _ (reverseBraiding T.Obj) _ _).inv ≫
              @wordChannel M _ _ T (reverseBraiding T.Obj) _ _ _ f (isExit L) (R false),
            (β_ _ _).inv ≫ wordChannel f (isExit L) (R true)) :
            sheetPair L T (fun _ => t) R ⊗ sheetPair L T (fun _ => s) R ⟶
              pointsPair T (channelPoint L f) R) ≫
        bundleCap h B W := by
  intro W R
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have hp : adjointHom (netChannel L act dir B f e) = (tensor T.Obj).map
      ((adjointHom (sheetChannel L B f W).1, adjointHom (sheetChannel L B f W).2) :
        pointsPair T (channelPoint L f) W ⟶
          sheetPair L T (fun _ => s) W ⊗ sheetPair L T (fun _ => t) W) ≫
      δ (tensor T.Obj) _ _ :=
    (adjointHom_comp _ _).trans
      (congrArg₂ (· ≫ ·) (adjointHom_tensor_map _) (adjointHom_μ B _ _))
  have key : ∀ [BraidedCategory T.Obj] (_ : ∀ X Y : T.Obj, adjointHom (β_ X Y).hom = (β_ X Y).inv)
      (w : List (Γ.SidePoint L.mid L.corner)),
      adjointHom (wordChannel f (isExit L) w) ▷ _ ≫ (α_ _ _ _).hom ≫
          _ ◁ ((α_ _ _ _).inv ≫ nestedCap (pointLabel_joinPoint (L := L) fun _ => t) w [] ▷ _ ≫
            (λ_ _).hom) ≫ nestedCap (pointLabel_joinPoint (L := L) fun _ => s) w [] =
        pointsObj T (channelPoint L f) w ◁ ((β_ _ _).inv ≫
          wordChannel f (isExit L) (w.map joinPoint).reverse) ≫ nestedCap h w [] := by
    intro _ hu w
    exact restrict_nested_caps _ _ _ _ _
      (wordChannel_comp_nestedCap hu (isExit_joinPoint L) f hf w [])
  refine (congrArg (fun x => x ▷ _ ≫ _) hp).trans ?_
  exact nested_tensor_restrict _ _ _ _ _
    (Prod.ext (@key (reverseBraiding T.Obj) (adjointHom_reverse_braiding B) (W false))
      (key (adjointHom_braiding_hom B) (W true)))

/-- **One term of two layers in channels** is the open vertex of the channels. -/
theorem layerTerm_restrict (r : D) (out : Bool) (e : Γ.SidePoint L.mid L.corner → Σ u, T.V t s u)
    (he : ∀ x, e (joinPoint x) = e x) (A A' : T.Obj) :
    adjointHom (netChannel L act dir B e (Γ.edge r)) ▷ (A ⊗ A') ≫
        layerTerm L act dir B r out e he A A' ≫
          (netChannel L act dir B e (Γ.edge (Γ.firstLeg dir r)) ▷ A ⊗ₘ
            netChannel L act dir B e (Γ.edge (Γ.secondLeg dir r)) ▷ A') =
      (channelFamily L act dir B r out e he).app A A' := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  refine Eq.trans (openVertex_map_restrict _ _ _ _ _ _ _ _ _ _
    (netChannel_root B (Γ.edge r) e he
      fun x => Prod.ext (congrArg Sigma.fst (he x)) (isExit_joinPoint L x)) A A') ?_
  unfold channelFamily openFamily
  refine congrArg (fun n => _ ◁ openVertex n _ _ _ A A' ≫ _) (Prod.ext ?_ ?_)
  · dsimp
    simp only [vertexShuffle_fst, vertexCups, Category.assoc]
    exact tensor_comp_merge _ _ _ _ _ _ _ _
      (@wordChannel_sixShuffle M _ _ T (reverseBraiding T.Obj) _ s t e (isExit L) _ _ _ _ _ _)
  · dsimp
    simp only [vertexShuffle_snd, vertexCups, Category.assoc]
    exact tensor_comp_merge _ _ _ _ _ _ _ _ (wordChannel_sixShuffle e (isExit L) _ _ _ _ _ _)

/-- The points of a corner word. -/
theorem mem_cornerWord {r : D} {out : Bool} {i : Fin 3} {x : Γ.SidePoint L.mid L.corner}
    (hx : x ∈ cornerWord L act r out i) :
    x.1 = wordCorner Γ r out i ∧ x.2.1 = true ∧ x.2.2.1 = out := by
  simp only [cornerWord, selectPoints, List.mem_filter, mem_sideWord] at hx
  exact hx.1

/-- A corner word has no point of its other sheet. -/
theorem joinPoint_notMem_cornerWord {r : D} {out : Bool} {i : Fin 3}
    {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ cornerWord L act r out i) :
    joinPoint x ∉ cornerWord L act r out i := fun h => by
  have := (mem_cornerWord h).2.2
  rw [(joinPoint_corner (mem_cornerWord hx).2.1).2.2, (mem_cornerWord hx).2.2] at this
  cases out <;> cases this

/-- Two corner words share no point, in either sheet. -/
theorem notMem_cornerWord_of_ne {r : D} {out : Bool} {i j : Fin 3} (hij : i ≠ j)
    {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ cornerWord L act r out i) :
    x ∉ cornerWord L act r out j ∧ joinPoint x ∉ cornerWord L act r out j := by
  have hd : wordCorner Γ r out i ≠ wordCorner Γ r out j := by
    have h1 := L.trivalent.rot_ne r
    have h2 := L.trivalent.rot_rot_ne r
    have h3 := L.trivalent.rot_rot_ne_rot r
    revert hij
    fin_cases i <;> fin_cases j <;> cases out <;>
      simp [wordCorner, h1, h2, h3, h1.symm, h2.symm, h3.symm]
  obtain ⟨h₁, hc, -⟩ := mem_cornerWord hx
  refine ⟨fun h => hd (h₁.symm.trans (mem_cornerWord h).1), fun h => hd (h₁.symm.trans ?_)⟩
  rw [← (joinPoint_corner hc).1]
  exact (mem_cornerWord h).1

/-- The channels of the corners of a vertex, continued by `ch`. -/
def cornerExtend [DecidableEq (Γ.SidePoint L.mid L.corner)] {K : Type*}
    (w : Fin 3 → List (Γ.SidePoint L.mid L.corner))
    (c₀ c₁ c₂ ch : Γ.SidePoint L.mid L.corner → K) : Γ.SidePoint L.mid L.corner → K :=
  rimExtend joinPoint (w 2) c₂ (rimExtend joinPoint (w 1) c₁ (rimExtend joinPoint (w 0) c₀ ch))

/-- The continued channels are constant across the sides, and unchanged at the middles. -/
theorem cornerExtend_props [DecidableEq (Γ.SidePoint L.mid L.corner)] {K : Type*} {r : D}
    {out : Bool} {ch : Γ.SidePoint L.mid L.corner → K} (hch : ∀ x, ch (joinPoint x) = ch x)
    (c₀ c₁ c₂ : Γ.SidePoint L.mid L.corner → K) :
    (∀ x, cornerExtend (cornerWord L act r out) c₀ c₁ c₂ ch (joinPoint x) =
        cornerExtend (cornerWord L act r out) c₀ c₁ c₂ ch x) ∧
      ∀ x, x.2.1 = false → cornerExtend (cornerWord L act r out) c₀ c₁ c₂ ch x = ch x := by
  have hj : ∀ i, ∀ x ∈ cornerWord L act r out i, joinPoint x ∉ cornerWord L act r out i :=
    fun i x hx => joinPoint_notMem_cornerWord hx
  have hi := L.isCurveFamily.involutive_join
  refine ⟨rimExtend_rim hi (hj 2) (rimExtend_rim hi (hj 1) (rimExtend_rim hi (hj 0) hch c₀) c₁) c₂,
    fun x hx => ?_⟩
  have h₁ : ∀ i, x ∉ cornerWord L act r out i := fun i h => by
    rw [(mem_cornerWord h).2.1] at hx; cases hx
  have h₂ : ∀ i, joinPoint x ∉ cornerWord L act r out i := fun i h => by
    have := (mem_cornerWord h).2.1
    rw [(joinPoint_mid hx).2.1] at this; cases this
  simp [cornerExtend, rimExtend, h₁, h₂]

/-- The choices of channels at the points of a corner. -/
noncomputable def cornerChoices [Fintype (Γ.SidePoint L.mid L.corner)]
    [DecidableEq (Γ.SidePoint L.mid L.corner)] {K : Type*} [Fintype K]
    (w : List (Γ.SidePoint L.mid L.corner)) (ch : Γ.SidePoint L.mid L.corner → K) :
    Finset (Γ.SidePoint L.mid L.corner → K) :=
  Fintype.piFinset fun a => if a ∈ w then Finset.univ else {ch a}

/-- **Two layers at a vertex** are the sum over the channels of the points of the corners. -/
theorem netFamily_comp_eq_sum [Fintype (Γ.SidePoint L.mid L.corner)]
    [DecidableEq (Γ.SidePoint L.mid L.corner)] (r : D) (out : Bool)
    (ch : Γ.SidePoint L.mid L.corner → Σ u, T.V t s u) (hch : ∀ x, ch (joinPoint x) = ch x)
    (A A' : T.Obj) :
    ((netFamily L act dir (fun _ => s) B r out).comp
        (netFamily L act dir (fun _ => t) B r out)).app A A' =
      ∑ c₀ ∈ cornerChoices (cornerWord L act r out 0) ch,
        ∑ c₁ ∈ cornerChoices (cornerWord L act r out 1) ch,
          ∑ c₂ ∈ cornerChoices (cornerWord L act r out 2) ch,
            layerTerm L act dir B r out (cornerExtend (cornerWord L act r out) c₀ c₁ c₂ ch)
              (cornerExtend_props hch c₀ c₁ c₂).1 A A' := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have hi := L.isCurveFamily.involutive_join
  have hnd : ∀ i, (cornerWord L act r out i).Nodup := by
    intro i
    refine List.Nodup.filter _ ?_
    have h : ((List.finRange (Γ.sidePoints L.mid L.corner (wordCorner Γ r out i) true out)).map
        fun j => (⟨_, true, out, j⟩ : Γ.SidePoint L.mid L.corner)).Nodup :=
      (List.nodup_finRange _).map fun a b hab => by simpa using hab
    unfold sideWord
    cases out
    · simpa using h
    · simpa using h
  have hsep := fun (i j : Fin 3) (hij : i ≠ j) x hx =>
    notMem_cornerWord_of_ne (L := L) (act := act) (r := r) (out := out) hij (x := x) hx
  have hP := fun i => pairCap_rimCap_eq_sum B (σ := joinPoint) (dir := isExit L) (s := s) (t := t)
    (isExit_joinPoint L) hi ch hch (hnd i) fun _ hx => joinPoint_notMem_cornerWord hx
  unfold netFamily SplitFamily.comp openFamily
  dsimp only
  refine (openVertex_comp_capped _ _ _ _ _ _ _ _ _ _ A A').trans ?_
  refine (openVertex_capped_sum _ _ _ (hP 0) (hP 1) (hP 2) _ _).trans ?_
  refine Finset.sum_congr rfl fun c₀ _ => Finset.sum_congr rfl fun c₁ _ =>
    Finset.sum_congr rfl fun c₂ _ => ?_
  have h₀ : ∀ x ∈ cornerWord L act r out 0, rimExtend joinPoint (cornerWord L act r out 0) c₀ ch x =
      cornerExtend (cornerWord L act r out) c₀ c₁ c₂ ch x := fun x hx => by
    simp [cornerExtend, rimExtend, hx, (hsep 0 1 (by decide) x hx).1,
      (hsep 0 1 (by decide) x hx).2, (hsep 0 2 (by decide) x hx).1, (hsep 0 2 (by decide) x hx).2]
  have h₁ : ∀ x ∈ cornerWord L act r out 1, rimExtend joinPoint (cornerWord L act r out 1) c₁ ch x =
      cornerExtend (cornerWord L act r out) c₀ c₁ c₂ ch x := fun x hx => by
    simp [cornerExtend, rimExtend, hx, (hsep 1 2 (by decide) x hx).1,
      (hsep 1 2 (by decide) x hx).2]
  have h₂ : ∀ x ∈ cornerWord L act r out 2, rimExtend joinPoint (cornerWord L act r out 2) c₂ ch x =
      cornerExtend (cornerWord L act r out) c₀ c₁ c₂ ch x := fun x hx => by
    simp [cornerExtend, rimExtend, hx]
  have he := (cornerExtend_props (act := act) (r := r) (out := out) hch c₀ c₁ c₂).1
  unfold layerTerm
  rw [rimTerm_congr B (isExit_joinPoint L) _ he h₀, rimTerm_congr B (isExit_joinPoint L) _ he h₁,
    rimTerm_congr B (isExit_joinPoint L) _ he h₂]
  rfl

/-- The points of the selected curves at a vertex whose channel does not change along its chord,
or else the two layers vanish in these channels. -/
theorem layerTerm_restrict_eq_zero (hdir : Γ.IsBranching dir) {r : D} (hr : Γ.IsRoot dir r)
    {out : Bool} (hout : dir (Γ.edge r) = r ↔ out = true)
    (ch e : Γ.SidePoint L.mid L.corner → Σ u, T.V t s u) (he : ∀ x, e (joinPoint x) = e x)
    (hmid : ∀ x, x.2.1 = false → e x = ch x) {x : Γ.SidePoint L.mid L.corner}
    (hx : Γ.vert x.1 = Γ.vert r) (hact : act (pointCurve L x) = true) (hne : e (L.chord x) ≠ e x)
    (A A' : T.Obj) :
    adjointHom (netChannel L act dir B ch (Γ.edge r)) ▷ (A ⊗ A') ≫
        layerTerm L act dir B r out e he A A' ≫
          (netChannel L act dir B ch (Γ.edge (Γ.firstLeg dir r)) ▷ A ⊗ₘ
            netChannel L act dir B ch (Γ.edge (Γ.secondLeg dir r)) ▷ A') = 0 := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have hcongr : ∀ d, (⟨_, netChannel L act dir B e d⟩ : Σ Y : T.Obj,
      netBundle L act dir T (fun _ => s) d ⊗ netBundle L act dir T (fun _ => t) d ⟶ Y) =
      ⟨_, netChannel L act dir B ch d⟩ := fun d =>
    netChannel_congr d fun top y hy => hmid y (mem_bundleWord.1 hy).1.2.1
  have transfer : ∀ (qR : Σ Y : T.Obj, netBundle L act dir T (fun _ => s) (Γ.edge r) ⊗
        netBundle L act dir T (fun _ => t) (Γ.edge r) ⟶ Y)
      (q₁ : Σ Y : T.Obj, netBundle L act dir T (fun _ => s) (Γ.edge (Γ.firstLeg dir r)) ⊗
        netBundle L act dir T (fun _ => t) (Γ.edge (Γ.firstLeg dir r)) ⟶ Y)
      (q₂ : Σ Y : T.Obj, netBundle L act dir T (fun _ => s) (Γ.edge (Γ.secondLeg dir r)) ⊗
        netBundle L act dir T (fun _ => t) (Γ.edge (Γ.secondLeg dir r)) ⟶ Y),
      qR = ⟨_, netChannel L act dir B ch _⟩ → q₁ = ⟨_, netChannel L act dir B ch _⟩ →
      q₂ = ⟨_, netChannel L act dir B ch _⟩ →
      adjointHom qR.2 ▷ (A ⊗ A') ≫ layerTerm L act dir B r out e he A A' ≫
        (q₁.2 ▷ A ⊗ₘ q₂.2 ▷ A') = 0 →
      adjointHom (netChannel L act dir B ch (Γ.edge r)) ▷ (A ⊗ A') ≫
        layerTerm L act dir B r out e he A A' ≫
          (netChannel L act dir B ch (Γ.edge (Γ.firstLeg dir r)) ▷ A ⊗ₘ
            netChannel L act dir B ch (Γ.edge (Γ.secondLeg dir r)) ▷ A') = 0 := by
    rintro _ _ _ rfl rfl rfl h
    exact h
  refine transfer _ _ _ (hcongr _) (hcongr _) (hcongr _) ?_
  rw [layerTerm_restrict]
  -- the point of the chord in the word of the vertex
  set g : Γ.SidePoint L.mid L.corner → Γ.SidePoint L.mid L.corner :=
    bif out then joinPoint else _root_.id with hg
  have hgg : ∀ y, g (g y) = y := by
    cases out
    · exact fun _ => rfl
    · exact L.isCurveFamily.involutive_join
  have hge : ∀ y, e (g y) = e y := by
    cases out
    · exact fun _ => rfl
    · exact he
  have hσ : ∀ y, vertexChord L out y = g (L.chord (g y)) := fun y => by cases out <;> rfl
  have hmem : g x ∈ vertexWord L act dir r out x.2.2.1 := by
    rw [vertexWord_eq hdir hr hout]
    exact List.mem_map.2 ⟨x, List.mem_filter.2 ⟨mem_hexagonWord.2 ⟨hx, rfl⟩, hact⟩, rfl⟩
  have hne' : e (vertexChord L out (g x)) ≠ e (g x) := by rwa [hσ, hgg, hge, hge]
  have hc := fun (l : M) top => isCups_vertexCups (T := T) (L := L) (act := act)
    (lab := fun _ : P => l) hdir hr hout top
  have hy : ∀ [BraidedCategory T.Obj], (λ_ (𝟙_ T.Obj)).inv ≫
      (wordCups (pointLabel_vertexChord (fun _ => s) out) (vertexWord L act dir r out x.2.2.1) ⊗ₘ
        wordCups (pointLabel_vertexChord (fun _ => t) out)
          (vertexWord L act dir r out x.2.2.1)) ≫
      wordChannel e (isExit L) (vertexWord L act dir r out x.2.2.1) = 0 := by
    intro _
    exact IsCups.wordChannel_eq_zero (isExit_vertexChord L out) (involutive_vertexChord out)
      (hc s _).1 (hc s _).2 (hc t _).2 e hmem hne'
  have hz : ∀ {W X Y Z : T.Obj} (f : 𝟙_ T.Obj ⟶ W) (g : W ⟶ X) (h : X ⟶ Y),
      f ≫ g ≫ h = 0 → ∀ k : Y ⟶ Z, f ≫ g ≫ h ≫ k = 0 := fun f g h e k => by
    rw [← Category.assoc g, ← Category.assoc, e, Limits.zero_comp]
  unfold channelFamily openFamily
  dsimp only
  refine (congrArg (fun f => _ ◁ f ≫ _) (openVertex_eq_zero _ ?_ _ _ _ A A')).trans ?_
  swap
  · simp
  · cases htop : x.2.2.1 <;> rw [htop] at hy
    · left
      exact hz _ _ _ (@hy (reverseBraiding T.Obj)) _
    · right
      exact hz _ _ _ hy _

variable {b : {dir : E → D // Γ.IsBranching dir}} {p₀ : P}

/-- **Channels that do not extend.** Two layers at a root vanish in channels that do not extend
along the chords and across the corners of the vertex. -/
theorem restrict_netFamily_comp_eq_zero (hact : ∀ q, act q = true ↔ q = p₀) {r : D}
    (hr : Γ.IsRoot b.1 r) (ch : Γ.SidePoint L.mid L.corner → Σ u, T.V t s u)
    (hch : ∀ x, ch (joinPoint x) = ch x)
    (hno : ¬∃ ext : Γ.SidePoint L.mid L.corner → Σ u, T.V t s u,
      ∀ x, Γ.vert x.1 = Γ.vert r → pointCurve L x = p₀ →
        (x.2.1 = false → ext x = ch x) ∧ ext (L.chord x) = ext x ∧
          (x.2.1 = true → ext (joinPoint x) = ext x))
    (A A' : T.Obj) :
    (((netFamily L act b.1 (fun _ => s) B r (decide (b.1 (Γ.edge r) = r))).comp
        (netFamily L act b.1 (fun _ => t) B r (decide (b.1 (Γ.edge r) = r)))).restrict
      (adjointHom (netChannel L act b.1 B ch _)) (netChannel L act b.1 B ch _)
      (netChannel L act b.1 B ch _)).app A A' = 0 := by
  classical
  unfold SplitFamily.restrict
  dsimp only
  rw [netFamily_comp_eq_sum B r _ ch hch]
  simp only [Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun c₀ _ => Finset.sum_eq_zero fun c₁ _ =>
    Finset.sum_eq_zero fun c₂ _ => ?_
  obtain ⟨he, hmid⟩ := cornerExtend_props (act := act) (r := r)
    (out := decide (b.1 (Γ.edge r) = r)) hch c₀ c₁ c₂
  by_contra h
  refine hno ⟨_, fun x hx hp => ⟨hmid x, ?_, fun _ => he x⟩⟩
  by_contra hne
  exact h (layerTerm_restrict_eq_zero B b.2 hr decide_eq_true_iff.symm ch _ he hmid hx
    ((hact _).2 hp) hne A A')

/-- **A constant channel.** Two layers at a root in a constant channel are the open vertex of its
label. -/
theorem restrict_netFamily_comp_const {r : D} (hr : Γ.IsRoot b.1 r) (k : Σ u, T.V t s u)
    (A A' : T.Obj) :
    (((netFamily L act b.1 (fun _ => s) B r (decide (b.1 (Γ.edge r) = r))).comp
        (netFamily L act b.1 (fun _ => t) B r (decide (b.1 (Γ.edge r) = r)))).restrict
      (adjointHom (netChannel L act b.1 B (fun _ => k) _)) (netChannel L act b.1 B (fun _ => k) _)
      (netChannel L act b.1 B (fun _ => k) _)).app A A' =
      (netFamily L act b.1 (fun _ => k.1) B r (decide (b.1 (Γ.edge r) = r))).app A A' := by
  classical
  let _ : BraidedCategory T.Obj := B.braidedCategory
  set out := decide (b.1 (Γ.edge r) = r) with hout'
  have hout : b.1 (Γ.edge r) = r ↔ out = true := decide_eq_true_iff.symm
  unfold SplitFamily.restrict
  dsimp only
  rw [netFamily_comp_eq_sum B r out (fun _ => k) fun _ => rfl]
  simp only [Preadditive.comp_sum, Preadditive.sum_comp]
  have honly : ∀ c₀ ∈ cornerChoices (cornerWord L act r out 0) (fun _ => k),
      ∀ c₁ ∈ cornerChoices (cornerWord L act r out 1) (fun _ => k),
      ∀ c₂ ∈ cornerChoices (cornerWord L act r out 2) (fun _ => k),
      (∀ x, Γ.vert x.1 = Γ.vert r → act (pointCurve L x) = true →
        cornerExtend (cornerWord L act r out) c₀ c₁ c₂ (fun _ => k) (L.chord x) =
          cornerExtend (cornerWord L act r out) c₀ c₁ c₂ (fun _ => k) x) →
      c₀ = (fun _ => k) ∧ c₁ = (fun _ => k) ∧ c₂ = (fun _ => k) := by
    intro c₀ h₀ c₁ h₁ c₂ h₂ hinv
    obtain ⟨he, hmid⟩ := cornerExtend_props (act := act) (r := r) (out := out)
      (ch := fun _ => k) (fun _ => rfl) c₀ c₁ c₂
    have hQ : ∀ x, Γ.vert x.1 = Γ.vert r → act (pointCurve L x) = true →
        cornerExtend (cornerWord L act r out) c₀ c₁ c₂ (fun _ => k) x = k :=
      fun x hx => vertex_induction (Q := fun x => act (pointCurve L x) = true →
          cornerExtend (cornerWord L act r out) c₀ c₁ c₂ (fun _ => k) x = k)
        (fun y _ hy _ => hmid y hy)
        (fun y hy h hp => by
          rw [pointCurve_chord] at hp
          exact (hinv y hy hp).trans (h hp))
        (fun y _ _ h hp => by
          rw [pointCurve_joinPoint] at hp
          exact (he y).trans (h hp)) x hx
    have hvert : ∀ i, ∀ x ∈ cornerWord L act r out i, Γ.vert x.1 = Γ.vert r ∧
        act (pointCurve L x) = true := fun i x hx => by
      refine ⟨?_, (List.mem_filter.1 hx).2⟩
      rw [(mem_cornerWord hx).1]
      fin_cases i <;> cases out <;> simp [wordCorner, Γ.vert_rot_apply]
    have hout₂ : ∀ {i j}, i ≠ j → ∀ x ∈ cornerWord L act r out i,
        x ∉ cornerWord L act r out j ∧ joinPoint x ∉ cornerWord L act r out j :=
      fun hij x hx => notMem_cornerWord_of_ne hij hx
    have hc : ∀ (i : Fin 3) c, c ∈ cornerChoices (cornerWord L act r out i) (fun _ => k) →
        (∀ x ∈ cornerWord L act r out i,
          cornerExtend (cornerWord L act r out) c₀ c₁ c₂ (fun _ => k) x = c x) →
        c = fun _ => k := by
      intro i c hc hval
      funext x
      by_cases hx : x ∈ cornerWord L act r out i
      · exact (hval x hx).symm.trans (hQ x (hvert i x hx).1 (hvert i x hx).2)
      · simpa [hx] using Fintype.mem_piFinset.1 hc x
    refine ⟨hc 0 c₀ h₀ fun x hx => ?_, hc 1 c₁ h₁ fun x hx => ?_, hc 2 c₂ h₂ fun x hx => ?_⟩
    · simp [cornerExtend, rimExtend, hx, (hout₂ (j := 1) (by decide) x hx).1,
        (hout₂ (j := 1) (by decide) x hx).2, (hout₂ (j := 2) (by decide) x hx).1,
        (hout₂ (j := 2) (by decide) x hx).2]
    · simp [cornerExtend, rimExtend, hx, (hout₂ (j := 2) (by decide) x hx).1,
        (hout₂ (j := 2) (by decide) x hx).2]
    · simp [cornerExtend, rimExtend, hx]
  have hvanish : ∀ c₀ ∈ cornerChoices (cornerWord L act r out 0) (fun _ => k),
      ∀ c₁ ∈ cornerChoices (cornerWord L act r out 1) (fun _ => k),
      ∀ c₂ ∈ cornerChoices (cornerWord L act r out 2) (fun _ => k),
      ¬(c₀ = (fun _ => k) ∧ c₁ = (fun _ => k) ∧ c₂ = (fun _ => k)) →
      adjointHom (netChannel L act b.1 B (fun _ => k) (Γ.edge r)) ▷ (A ⊗ A') ≫
        layerTerm L act b.1 B r out (cornerExtend (cornerWord L act r out) c₀ c₁ c₂ fun _ => k)
            (cornerExtend_props (fun _ => rfl) c₀ c₁ c₂).1 A A' ≫
          (netChannel L act b.1 B (fun _ => k) (Γ.edge (Γ.firstLeg b.1 r)) ▷ A ⊗ₘ
            netChannel L act b.1 B (fun _ => k) (Γ.edge (Γ.secondLeg b.1 r)) ▷ A') = 0 := by
    intro c₀ h₀ c₁ h₁ c₂ h₂ hne
    by_contra h
    refine hne (honly c₀ h₀ c₁ h₁ c₂ h₂ fun x hx hp => ?_)
    by_contra hx'
    exact h (layerTerm_restrict_eq_zero B b.2 hr hout (fun _ => k) _ _
      (cornerExtend_props (fun _ => rfl) c₀ c₁ c₂).2 hx hp hx' A A')
  have hk : ∀ i, (fun _ => k) ∈ cornerChoices (cornerWord L act r out i) (fun _ => k) := fun i =>
    Fintype.mem_piFinset.2 fun x => by split_ifs <;> simp
  rw [Finset.sum_eq_single _ (fun c₀ h₀ hc => Finset.sum_eq_zero fun c₁ h₁ =>
      Finset.sum_eq_zero fun c₂ h₂ => hvanish c₀ h₀ c₁ h₁ c₂ h₂ fun h => hc h.1)
      (fun h => absurd (hk 0) h),
    Finset.sum_eq_single _ (fun c₁ h₁ hc => Finset.sum_eq_zero fun c₂ h₂ =>
      hvanish _ (hk 0) c₁ h₁ c₂ h₂ fun h => hc h.2.1) (fun h => absurd (hk 1) h),
    Finset.sum_eq_single _ (fun c₂ h₂ hc => hvanish _ (hk 0) _ (hk 1) c₂ h₂ fun h => hc h.2.2)
      (fun h => absurd (hk 2) h)]
  have hconst : cornerExtend (cornerWord L act r out) (fun _ => k) (fun _ => k) (fun _ => k)
      (fun _ => k) = fun _ => k := funext fun x => by simp [cornerExtend, rimExtend]
  have hterm : ∀ e (he : ∀ x, e (joinPoint x) = e x), e = (fun _ => k) →
      layerTerm L act b.1 B r out e he A A' =
        layerTerm L act b.1 B r out (fun _ => k) (fun _ => rfl) A A' := by
    rintro _ _ rfl
    rfl
  rw [hterm _ _ hconst, layerTerm_restrict]
  have hc := fun (l : M) top => isCups_vertexCups (T := T) (L := L) (act := act)
    (lab := fun _ : P => l) b.2 hr hout top
  have hy : ∀ [BraidedCategory T.Obj] top, (λ_ (𝟙_ T.Obj)).inv ≫
      (wordCups (pointLabel_vertexChord (fun _ => s) out) (vertexWord L act b.1 r out top) ⊗ₘ
        wordCups (pointLabel_vertexChord (fun _ => t) out) (vertexWord L act b.1 r out top)) ≫
      wordChannel (fun _ => k) (isExit L) (vertexWord L act b.1 r out top) =
      wordCups (pointLabel_vertexChord (fun _ => k.1) out) (vertexWord L act b.1 r out top) := by
    intro _ top
    exact ((IsCups.wordChannel (isExit_vertexChord L out) (hc s _).1 (hc s _).2 (hc t _).2
      (fun _ => k) fun _ => rfl).unique (hc k.1 top).1 (hc k.1 top).2).symm
  have reassoc₃ : ∀ {W X Y Z : T.Obj} (f : 𝟙_ T.Obj ⟶ W) (g : W ⟶ X) (h : X ⟶ Y) (k : Y ⟶ Z)
      {y : 𝟙_ T.Obj ⟶ Y}, f ≫ g ≫ h = y → f ≫ g ≫ h ≫ k = y ≫ k := by
    rintro W X Y Z f g h k _ rfl
    simp
  unfold channelFamily netFamily openFamily vertexCups
  dsimp only
  refine congrArg (fun n => _ ◁ openVertex n _ _ _ A A' ≫ _) (Prod.ext ?_ ?_)
  · exact reassoc₃ _ _ _ _ (@hy (reverseBraiding T.Obj) false)
  · exact reassoc₃ _ _ _ _ (hy true)

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- **The nets of one curve multiply by the fusion rules.** -/
theorem netOperator_mul_eq_sum (hact : ∀ q, act q = true ↔ q = p₀) :
    netOperator L act (fun _ => s) B b * netOperator L act (fun _ => t) B b =
      ∑ u, (Fintype.card (T.V s t u) : ℂ) • netOperator L act (fun _ => u) B b :=
  netOperator_mul_eq_sum_channels hact
    (fun _ hr k A A' => restrict_netFamily_comp_const B hr k A A')
    (fun _ hr ch hch hno A A' => restrict_netFamily_comp_eq_zero B hact hr ch hch hno A A')

end LatticeConjectures.Modular
