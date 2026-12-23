import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.EquivalencePrecomp
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.LocalAlongLifts
import Canon.Lemmas.InfinityCat.RelativeAdjoint.PrismExtension
import Canon.Lemmas.TangleGeneral.Fibration.Trivial

/-!
# Contractibility of fibres is local

Let `f : W ⟶ M` be a left fibration of left fibrations over `B`, both local along maps of cones
`g : K ⟶ K'` into a vertex of `M`.  If every vertex of `M` is the apex of such a cone over whose
base the fibres of `f` are contractible, then `f` is a trivial fibration.  For the cones of a
descent condition this says that a map of stacks which is an equivalence locally on the target is
an equivalence.

## Main results

* `InfinityCat.LeftLocalization.Restricts.lift`: locality passes to a map of local left
  fibrations.
* `SSet.leftFibrations.exists_filler_of_locally`: the criterion for one fibre.
* `SSet.leftFibrations.rlp_monomorphisms_of_locally`: the criterion.
* `SSet.leftFibrations.mem_of_locally`: a full simplicial subset with contractible fibres that
  is everything locally is everything.
-/

universe u

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat.LeftLocalization

variable {B : SSet.{u}} {K K' W M : Over B} {g : K ⟶ K'} [Mono g.left]

/-- A left fibration between left fibrations local along a monomorphism is local along its
lifts. -/
theorem Restricts.lift (hW : leftFibrations W.hom) (hM : leftFibrations M.hom) (f : W ⟶ M)
    (hf : leftFibrations f.left) (hgW : Restricts g W) (hgM : Restricts g M) (b : K' ⟶ M) :
    Restricts (Over.homMk g.left rfl : Over.mk (g.left ≫ b.left) ⟶ Over.mk b.left)
      (Over.mk f.left) := by
  have hw := IsLocalAlong.isWeakEquivalence_precomp_lift hM hW f hf
    ((restricts_iff_isLocalAlong hM g).1 hgM) ((restricts_iff_isLocalAlong hW g).1 hgW) b
  have := hf.fibration_precomp g.left (rfl : g.left ≫ b.left = _)
  exact @TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence _ _ _ this hw

end InfinityCat.LeftLocalization

namespace SSet.leftFibrations

open InfinityCat InfinityCat.LeftLocalization

variable {B : SSet.{u}} {W M : Over B}

/-- A map of left fibrations fills boundaries in the fibre over a vertex of the target that is
the apex of a cone, along which source and target are local, over whose base it has contractible
fibres. -/
theorem exists_filler_of_locally (hW : leftFibrations W.hom) (hM : leftFibrations M.hom)
    (f : W ⟶ M) (hf : leftFibrations f.left) {y : M.left _⦋0⦌}
    (h : ∃ (K K' : Over B) (g : K ⟶ K') (_ : Mono g.left) (b : K' ⟶ M)
      (t : K'.left _⦋0⦌), Restricts g W ∧ Restricts g M ∧
        leftAnodyne (SSet.const t : (Δ[0] : SSet.{u}) ⟶ K'.left) ∧ b.left.app _ t = y ∧
        ∀ s : K.left _⦋0⦌, (MorphismProperty.monomorphisms SSet.{u}).rlp
          (pullback.snd f.left
            (SSet.const ((g.left ≫ b.left).app _ s) : (Δ[0] : SSet.{u}) ⟶ M.left)))
    (n : ℕ) (u : (∂Δ[n] : SSet.{u}) ⟶ W.left) (hu : u ≫ f.left = SSet.const y) :
    ∃ w : Δ[n] ⟶ W.left, ∂Δ[n].ι ≫ w = u ∧ w ≫ f.left = SSet.const y := by
  obtain ⟨K, K', g, _, b, t, hgW, hgM, ht, rfl, hfib⟩ := h
  have hlift := Restricts.lift hW hM f hf hgW hgM b
  let P : Over M.left := Over.mk (SSet.const (b.left.app _ t) : (Δ[0] : SSet.{u}) ⟶ M.left)
  let ct : P ⟶ Over.mk b.left := Over.homMk (SSet.const t) (SSet.const_comp _ _)
  have hpt : Restricts ct (Over.mk f.left) := restricts_of_leftAnodyne ct ht hf
  -- the part over the base of the cone is contractible
  let q : pullback f.left (g.left ≫ b.left) ⟶ K.left := pullback.snd _ _
  have hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q := by
    refine leftFibrations.rlp_monomorphisms_of_fibres
      (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
        (IsPullback.of_hasPullback f.left (g.left ≫ b.left)) hf) fun s m v hv => ?_
    have hl := hfib s (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι
      (MorphismProperty.monomorphisms.infer_property _)
    let z : ∀ Z : SSet.{u}, Z ⟶ Δ[0] := fun Z => SSet.stdSimplex.isTerminalObj₀.from Z
    have sq : CommSq
        (pullback.lift (v ≫ pullback.fst _ _) (z _) (by
          rw [Category.assoc, pullback.condition]
          change (v ≫ q ≫ g.left ≫ b.left) = _
          rw [reassoc_of% hv, SSet.comp_const, SSet.const_comp]))
        (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι
        (pullback.snd f.left
          (SSet.const ((g.left ≫ b.left).app _ s) : (Δ[0] : SSet.{u}) ⟶ M.left)) (z _) :=
      ⟨SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    refine ⟨pullback.lift (sq.lift ≫ pullback.fst _ _) (SSet.const s) ?_, ?_, pullback.lift_snd _ _ _⟩
    · exact (Category.assoc _ _ _).trans ((congrArg (sq.lift ≫ ·) pullback.condition).trans
        (SSet.const_comp _ _).symm)
    · refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, sq.fac_left, pullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, SSet.comp_const]
        exact hv.symm
  -- transport the boundary to the cone
  let r := restr ct (Over.mk f.left)
  have hu' : (snd (Δ[0] : SSet.{u}) _ ≫ u) ≫ f.left = fst _ _ ≫ P.hom := by
    rw [Category.assoc, hu, SSet.comp_const]
    exact (SSet.comp_const _ _).symm
  have sσ : CommSq (initial.to (mapOver b.left f.left)) (initial.to _) r
      (𝟙 (mapOver P.hom f.left)) := ⟨initial.hom_ext _ _⟩
  have := hpt (initial.to (mapOver P.hom f.left)) (MorphismProperty.monomorphisms.infer_property _)
  let a := (mapOver.curry P.hom f.left (snd _ _ ≫ u) hu') ≫ sσ.lift
  have ha : a ≫ r = mapOver.curry P.hom f.left (snd _ _ ≫ u) hu' := by
    rw [Category.assoc, sσ.fac_right, Category.comp_id]
  let u' : K'.left ⊗ (∂Δ[n] : SSet.{u}) ⟶ W.left := (K'.left ◁ a) ≫ mapOver.ev b.left f.left
  have hu'f : u' ≫ f.left = fst _ _ ≫ b.left := by
    simp only [u', Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc]
  -- fill over the base of the cone
  let j : (∂Δ[n] : SSet.{u}) ⟶ Δ[n] := (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
  have : Mono (K.left ◁ j) := InfinityCat.mono_whiskerLeft _
  have := hq (K.left ◁ j) (MorphismProperty.monomorphisms.infer_property _)
  have sv : CommSq (pullback.lift ((g.left ▷ _) ≫ u') (fst _ _) (by
      rw [Category.assoc, hu'f, whiskerRight_fst_assoc]))
      (K.left ◁ j) q (fst _ _) := ⟨by rw [pullback.lift_snd, whiskerLeft_fst]⟩
  obtain ⟨w, hw, hwu, -⟩ := exists_extension (j := (Over.homMk g.left rfl :
      Over.mk (g.left ≫ b.left) ⟶ Over.mk b.left)) (V := Over.mk f.left)
    (hlift j (MorphismProperty.monomorphisms.infer_property _)) u' (sv.lift ≫ pullback.fst _ _)
    hu'f (by
      change (sv.lift ≫ pullback.fst _ _) ≫ f.left = _
      rw [Category.assoc, pullback.condition]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.left ≫ b.left) sv.fac_right))
    ((pullback.lift_fst _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _) sv.fac_left).symm.trans
      (Category.assoc _ _ _)))
  refine ⟨lift (SSet.const t) (𝟙 _) ≫ w, ?_, ?_⟩
  · have e₁ : (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ lift (SSet.const t) (𝟙 _) =
        lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ (ct.left ▷ _) ≫ (K'.left ◁ j) := by
      ext1
      · simp [ct]
      · simp [j]
    rw [← Category.assoc, e₁, Category.assoc, Category.assoc]
    refine (congrArg (fun x => _ ≫ _ ≫ x) hwu).trans ?_
    simp only [u']
    have e₂ : (ct.left ▷ _) ≫ (K'.left ◁ a) ≫ mapOver.ev b.left f.left = snd _ _ ≫ u := by
      refine ((whisker_exchange_assoc ct.left a _).symm.trans (congrArg (P.left ◁ a ≫ ·)
        (mapOver.whiskerLeft_precomp_ev ct.left (Over.w ct) f.left).symm)).trans ?_
      refine (MonoidalCategory.whiskerLeft_comp_assoc _ _ _ _).symm.trans ?_
      exact (congrArg (fun x => (P.left ◁ x) ≫ mapOver.ev P.hom f.left) ha).trans
        (mapOver.whiskerLeft_curry_ev _ _ _ _)
    refine (congrArg (_ ≫ ·) e₂).trans ?_
    exact (lift_snd_assoc _ _ _).trans (Category.id_comp _)
  · rw [Category.assoc]
    refine (congrArg (_ ≫ ·) hw).trans ?_
    change lift (SSet.const t) (𝟙 _) ≫ fst _ _ ≫ b.left = _
    rw [lift_fst_assoc, SSet.const_comp]

/-- A map of left fibrations is a trivial fibration when each vertex of the target is the apex of
a cone, along which source and target are local, over whose base it has contractible fibres. -/
theorem rlp_monomorphisms_of_locally (hW : leftFibrations W.hom) (hM : leftFibrations M.hom)
    (f : W ⟶ M) (hf : leftFibrations f.left)
    (h : ∀ y : M.left _⦋0⦌, ∃ (K K' : Over B) (g : K ⟶ K') (_ : Mono g.left) (b : K' ⟶ M)
      (t : K'.left _⦋0⦌), Restricts g W ∧ Restricts g M ∧
        leftAnodyne (SSet.const t : (Δ[0] : SSet.{u}) ⟶ K'.left) ∧ b.left.app _ t = y ∧
        ∀ s : K.left _⦋0⦌, (MorphismProperty.monomorphisms SSet.{u}).rlp
          (pullback.snd f.left
            (SSet.const ((g.left ≫ b.left).app _ s) : (Δ[0] : SSet.{u}) ⟶ M.left))) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp f.left :=
  hf.rlp_monomorphisms_of_fibres fun y => exists_filler_of_locally hW hM f hf (h y)

/-- Over a base, a full simplicial subset with contractible fibres that is closed under
paths in the fibres is everything when each vertex is a value of a cone, along which the object
is local, whose base lands in it. -/
theorem mem_of_locally {F : Over B} (P : Set (F.left _⦋0⦌))
    (hP : (MorphismProperty.monomorphisms SSet.{u}).rlp ((fullSubcomplex F.left P).ι ≫ F.hom))
    (hclosed : ∀ (z : B _⦋0⦌) (l : Δ[1] ⟶ F.left), l ≫ F.hom = SSet.const z →
      l.app _ (stdSimplex.obj₀Equiv.symm 0) ∈ P → l.app _ (stdSimplex.obj₀Equiv.symm 1) ∈ P)
    (h : ∀ x : F.left _⦋0⦌, ∃ (K K' : Over B) (g : K ⟶ K') (_ : Mono g.left) (b : K' ⟶ F)
      (t : K'.left _⦋0⦌), Restricts g F ∧ b.left.app _ t = x ∧
        ∀ s : K.left _⦋0⦌, (g.left ≫ b.left).app _ s ∈ P)
    (x : F.left _⦋0⦌) : x ∈ P := by
  obtain ⟨K, K', g, _, b, t, hg, rfl, hs⟩ := h x
  let S := fullSubcomplex F.left P
  let i : (S : SSet.{u}) ⟶ F.left := S.ι
  have hsec := hP (initial.to B) (MorphismProperty.monomorphisms.infer_property _)
  have sσ : CommSq (initial.to (S : SSet.{u})) (initial.to B) (i ≫ F.hom) (𝟙 B) :=
    ⟨initial.hom_ext _ _⟩
  let σ : B ⟶ (S : SSet.{u}) := sσ.lift
  have hσ : σ ≫ i ≫ F.hom = 𝟙 B := sσ.fac_right
  let b₀ : K.left ⟶ (S : SSet.{u}) := Subcomplex.lift (g.left ≫ b.left) (by
    rintro m _ ⟨z, rfl⟩ v
    rw [← NatTrans.naturality_apply]
    exact hs _)
  have hb₀ : b₀ ≫ i = g.left ≫ b.left := rfl
  -- the section and the point on the two ends, over the apex and over the base
  obtain ⟨G, hG, hG₁, hG₀⟩ := InfinityCat.exists_boundaryOne_family (π := F.hom)
    (K'.hom ≫ σ ≫ i) b.left (fst _ _ ≫ K'.hom)
    (by rw [ι₀_fst_assoc, Category.assoc, Category.assoc, hσ, Category.comp_id])
    (by rw [ι₁_fst_assoc, Over.w b])
  obtain ⟨G', hG', hG'₁, hG'₀⟩ := InfinityCat.exists_boundaryOne_family (π := i ≫ F.hom)
    (K.hom ≫ σ) b₀ (fst _ _ ≫ K.hom)
    (by rw [ι₀_fst_assoc, Category.assoc, hσ, Category.comp_id])
    (by rw [ι₁_fst_assoc, reassoc_of% hb₀, Over.w b, Over.w g])
  let j : (∂Δ[1] : SSet.{u}) ⟶ Δ[1] := (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι
  have : Mono (K.left ◁ j) := InfinityCat.mono_whiskerLeft _
  have hl := hP (K.left ◁ j) (MorphismProperty.monomorphisms.infer_property _)
  have sl : CommSq G' (K.left ◁ j) (i ≫ F.hom) (fst _ _ ≫ K.hom) := ⟨hG'⟩
  have hGG : (g.left ▷ _) ≫ G = G' ≫ i := by
    refine MonoidalClosed.curry_injective (boundary.hom_ext fun a => ?_)
    rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left]
    refine congrArg MonoidalClosed.curry ?_
    rw [whisker_exchange_assoc]
    fin_cases a <;> dsimp only
    · refine (congrArg (g.left ▷ _ ≫ ·) hG₀).trans
        (Eq.trans ?_ ((congrArg (· ≫ i) hG'₀).symm.trans (Category.assoc _ _ _)))
      rw [whiskerRight_fst_assoc, Category.assoc, hb₀]
    · refine (congrArg (g.left ▷ _ ≫ ·) hG₁).trans
        (Eq.trans ?_ ((congrArg (· ≫ i) hG'₁).symm.trans (Category.assoc _ _ _)))
      rw [whiskerRight_fst_assoc, ← Over.w g]
      simp only [Category.assoc]
  obtain ⟨w, hw, hwu, -⟩ := exists_extension
    (hg j (MorphismProperty.monomorphisms.infer_property _)) G (sl.lift ≫ i)
    (by rw [hG, whiskerLeft_fst_assoc]) (by rw [Category.assoc, sl.fac_right])
    (by rw [hGG, ← Category.assoc, sl.fac_left])
  obtain ⟨h₀, h₁⟩ := InfinityCat.ends_of_boundaryOne hwu hG₁ hG₀
  let l : Δ[1] ⟶ F.left := lift (SSet.const t) (𝟙 _) ≫ w
  have ht : ∀ v, (SSet.const t : Δ[1] ⟶ K'.left).app (op ⦋0⦌) v = t := fun v => by simp
  have hv : ∀ v : (Δ[1] : SSet.{u}) _⦋0⦌, (SSet.const v : K'.left ⟶ Δ[1]).app (op ⦋0⦌) t = v :=
    fun v => by simp
  have hl₀ : l.app _ (stdSimplex.obj₀Equiv.symm 0) = (i.app _ (σ.app _ (K'.hom.app _ t))) :=
    (congrArg (fun z => w.app _ (z, stdSimplex.obj₀Equiv.symm 0)) (ht _)).trans
      ((congrArg (fun z => w.app (op ⦋0⦌) (t, z)) (hv _).symm).trans
        (ConcreteCategory.congr_hom (congr_app h₀ (op ⦋0⦌)) t))
  have hl₁ : l.app _ (stdSimplex.obj₀Equiv.symm 1) = b.left.app _ t :=
    (congrArg (fun z => w.app _ (z, stdSimplex.obj₀Equiv.symm 1)) (ht _)).trans
      ((congrArg (fun z => w.app (op ⦋0⦌) (t, z)) (hv _).symm).trans
        (ConcreteCategory.congr_hom (congr_app h₁ (op ⦋0⦌)) t))
  rw [← hl₁]
  refine hclosed (K'.hom.app _ t) l ?_ ?_
  · simp only [l, Category.assoc, hw, lift_fst_assoc, SSet.const_comp]
  · rw [hl₀]
    change (σ.app _ (K'.hom.app _ t)).1 ∈ P
    have := (σ.app _ (K'.hom.app _ t)).2 (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at this

end SSet.leftFibrations
