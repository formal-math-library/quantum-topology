/-
Reading the free category back from the diagrams of its images among handlebodies.
-/
import Canon.CategoryTheory.Monoidal.BPHopf.StructureMaps
import Canon.Lemmas.HandleCalculus.FreeBPHopf.HandleFunctor
import Canon.Lemmas.HandleCalculus.FreeBPHopf.ReadBack.Diagrams
import Canon.Lemmas.HandleCalculus.FreeBPHopf.ReadBack.Values
import Canon.Lemmas.HandleCalculus.FreeBPHopf.WordInduction

/-!
# Reading back a morphism from its handlebody

A standard state has the chords of the pairs of ends `2 r`, `2 r + 1` and carries a morphism
`A ⟶ Y` of the free category.  If the elementary operations act on these states as the structure
morphisms, a diagram of the image of `f` takes the standard state of `x` to that of `x ≫ f`; so a
semantics invariant under 2-deformations makes the functor to handlebodies faithful.

## Main results

* `HandleCalculus.FreeBP.readsBack`: a diagram of the image of `f` acts on standard states as `f`.
* `HandleCalculus.FreeBP.handleFunctor_faithful`: faithfulness.
-/

open CategoryTheory MonoidalCategory PROB PROB.Presented FreeBPHopfCat Kirby
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.FreeBP

/-- Two diagrams side by side, read between pairs of ends. -/
def pairsDiagram {s s' t t' : ℕ} (D : KirbyDiagram (2 * s) (2 * s'))
    (E : KirbyDiagram (2 * t) (2 * t')) : KirbyDiagram (2 * (s + t)) (2 * (s' + t')) :=
  ((KirbyDiagram.strands (Nat.mul_add 2 s t)).comp (D.tensor E)).comp
    (KirbyDiagram.strands (Nat.mul_add 2 s' t').symm)

/-- The class of diagrams side by side. -/
theorem homMk_pairsDiagram {s s' t t' : ℕ} (D : KirbyDiagram (2 * s) (2 * s'))
    (E : KirbyDiagram (2 * t) (2 * t')) :
    KirbyTangleCat.homMk (pairsDiagram D E) =
      pairsTensor (KirbyTangleCat.homMk D) (KirbyTangleCat.homMk E) := by
  rw [pairsDiagram, KirbyTangleCat.homMk_comp, KirbyTangleCat.homMk_comp,
    KirbyTangleCat.homMk_strands, KirbyTangleCat.homMk_strands, Category.assoc]
  rfl

/-- The operation of diagrams side by side. -/
theorem op_pairsDiagram (O : LayeredOps) {s s' t t' : ℕ} (D : KirbyDiagram (2 * s) (2 * s'))
    (E : KirbyDiagram (2 * t) (2 * t')) (i : ℕ) (u : O.St) :
    O.op (pairsDiagram D E) i u = O.op E (i + 2 * s') (O.op D i u) := by
  rw [pairsDiagram, O.op_comp, O.op_comp, O.op_strands, O.op_strands, O.op_tensor]

variable (H : BPHopfObj HandlebodyCat.one) (O : LayeredOps) {A : FreeBPHopfCat}
  (std : Elem A FreeBPHopfCat.gen → O.St)

/-- Every diagram of the image of `f` takes the standard state of `x` to that of `x ≫ f`. -/
def ReadsBack ⦃X Y : FreeBPHopfCat⦄ (f : X ⟶ Y) : Prop :=
  ∀ (x : A ⟶ X) (T : KirbyDiagram (2 * X.rank) (2 * Y.rank)),
    KirbyTangleCat.homMk T = HandlebodyCat.tangle ((handleFunctor H).map f) →
      O.op T 0 (std (rankElem x)) = std (rankElem (x ≫ f))

variable {H O std}

/-- A word acts on standard states as a morphism, at every pair of ends. -/
def WordValue (H : BPHopfObj HandlebodyCat.one) (O : LayeredOps)
    (std : Elem A FreeBPHopfCat.gen → O.St) {a b : ℕ} (w : Word Op a b) : Prop :=
  ∃ T : KirbyDiagram (2 * a) (2 * b),
    KirbyTangleCat.homMk T = HandlebodyCat.tangle (evalWord (opValue H) w) ∧
      ∀ (l : ℕ) (x : Elem A FreeBPHopfCat.gen), l + a ≤ x.1 →
        O.op T (2 * l) (std x) =
          std (place l (powHom (Presented.homMk w : (⟨a⟩ : FreeBPHopfCat) ⟶ ⟨b⟩)) x)

section

variable (L : LayeredLaws O) (V : StdValues O std)
  (hinv : ∀ {a b : ℕ} {f g : KirbyDiagram a b}, KirbyDiagram.TwoDeformation f g → O.Sem f g)

include V in
/-- Standard states have short chords. -/
theorem shortChords_std (x : Elem A FreeBPHopfCat.gen) {l n : ℕ} (h : l + n ≤ x.1) :
    ShortChords O (2 * l) n (std x) :=
  ⟨by rw [V.size_std]; omega, fun r hr => by
    rw [← Nat.mul_add]
    exact V.mate_std x (by omega)⟩

include hinv V in
/-- One diagram of the image suffices. -/
theorem readsBack_of_diagram {X Y : FreeBPHopfCat} {f : X ⟶ Y}
    (T₀ : KirbyDiagram (2 * X.rank) (2 * Y.rank))
    (hT₀ : KirbyTangleCat.homMk T₀ = HandlebodyCat.tangle ((handleFunctor H).map f))
    (h : ∀ x : A ⟶ X, O.op T₀ 0 (std (rankElem x)) = std (rankElem (x ≫ f))) :
    ReadsBack H O std f := by
  intro x T hT
  rw [← h x]
  exact hinv (Quotient.exact (hT.trans hT₀.symm)) 0 _
    (le_of_le_of_eq (Nat.le_of_eq (Nat.zero_add _)) (V.size_std (rankElem x)).symm)

include hinv V L in
/-- Identities read back. -/
theorem readsBack_id (X : FreeBPHopfCat) : ReadsBack H O std (𝟙 X) := by
  refine readsBack_of_diagram V hinv (idDiagram X.rank) ?_ fun x => ?_
  · rw [CategoryTheory.Functor.map_id]
    rfl
  · rw [Category.comp_id]
    exact L.op_idDiagram X.rank (shortChords_std V (rankElem x) (l := 0)
      (by rw [rankElem_fst]; omega))

include hinv V in
/-- Composites read back. -/
theorem readsBack_comp ⦃X Y Z : FreeBPHopfCat⦄ (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : ReadsBack H O std f) (hg : ReadsBack H O std g) : ReadsBack H O std (f ≫ g) := by
  obtain ⟨T, hT⟩ : ∃ T : KirbyDiagram (2 * X.rank) (2 * Y.rank),
      KirbyTangleCat.homMk T = HandlebodyCat.tangle ((handleFunctor H).map f) :=
    KirbyTangleCat.homMk_surjective _
  obtain ⟨T', hT'⟩ : ∃ T : KirbyDiagram (2 * Y.rank) (2 * Z.rank),
      KirbyTangleCat.homMk T = HandlebodyCat.tangle ((handleFunctor H).map g) :=
    KirbyTangleCat.homMk_surjective _
  refine readsBack_of_diagram V hinv (T.comp T') ?_ fun x => ?_
  · exact (congrArg₂ (· ≫ ·) hT hT').trans
      (congrArg HandlebodyCat.tangle ((handleFunctor H).map_comp f g).symm)
  · rw [O.op_comp, hf x T hT, hg (x ≫ f) T' hT', Category.assoc]

include hinv V L in
/-- A morphism inverse to one that reads back reads back. -/
theorem readsBack_inverse {X Y : FreeBPHopfCat} {f : X ⟶ Y} {g : Y ⟶ X}
    (hf : ReadsBack H O std f) (h : f ≫ g = 𝟙 X) (h' : g ≫ f = 𝟙 Y) :
    ReadsBack H O std g := by
  obtain ⟨T, hT⟩ : ∃ T : KirbyDiagram (2 * X.rank) (2 * Y.rank),
      KirbyTangleCat.homMk T = HandlebodyCat.tangle ((handleFunctor H).map f) :=
    KirbyTangleCat.homMk_surjective _
  intro x T' hT'
  have e := hf (x ≫ g) T hT
  rw [Category.assoc, h', Category.comp_id] at e
  have e' : ReadsBack H O std (f ≫ g) := h ▸ readsBack_id L V hinv X
  have e'' := e' (x ≫ g) (T.comp T')
    ((congrArg₂ (· ≫ ·) hT hT').trans
      (congrArg HandlebodyCat.tangle ((handleFunctor H).map_comp f g).symm))
  rw [O.op_comp, e, h, Category.comp_id] at e''
  exact e''

include hinv V L in
/-- Placed inverses read back. -/
theorem holdsPlaced_inverse {X Y : FreeBPHopfCat} {f : X ⟶ Y} {g : Y ⟶ X}
    (hf : HoldsPlaced (ReadsBack H O std) f) (h : f ≫ g = 𝟙 X) (h' : g ≫ f = 𝟙 Y) :
    HoldsPlaced (ReadsBack H O std) g := fun M N =>
  readsBack_inverse L V hinv (hf M N)
    (by rw [← comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp, h]; simp)
    (by rw [← comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp, h']; simp)

include hinv V L in
/-- A word with a value on standard states reads back in all positions. -/
theorem holdsPlaced_of_wordValue {a b : ℕ} {w : Word Op a b} (h : WordValue H O std w) :
    HoldsPlaced (ReadsBack H O std) (Presented.homMk w : (⟨a⟩ : FreeBPHopfCat) ⟶ ⟨b⟩) := by
  obtain ⟨T, hT, hv⟩ := h
  rintro ⟨l⟩ ⟨r⟩
  refine readsBack_of_diagram V hinv
    (pairsDiagram (pairsDiagram (idDiagram l) T) (idDiagram r)) ?_ fun x => ?_
  · rw [homMk_pairsDiagram, homMk_pairsDiagram, hT]
    rfl
  · have hx : l + a ≤ (rankElem x).1 := Nat.le_add_right _ _
    have h₀ := L.op_idDiagram l (shortChords_std V (rankElem x) (l := 0) (n := l)
      (show 0 + l ≤ l + a + r by omega))
    have h₁ := L.op_idDiagram r (shortChords_std V
      (rankElem (x ≫ ((⟨l⟩ : FreeBPHopfCat) ◁ Presented.homMk w) ▷ ⟨r⟩)) (l := l + b)
      (Nat.le_refl _))
    have h₂ := (hv l _ hx).trans (congrArg std (place_rankElem _ l r x))
    change O.op (pairsDiagram (pairsDiagram (idDiagram l) T) (idDiagram r)) (2 * 0) _ = _
    rw [op_pairsDiagram, op_pairsDiagram, h₀, show 2 * 0 + 2 * l = 2 * l by omega, h₂,
      show 2 * 0 + 2 * (l + b) = 2 * (l + b) by omega]
    exact h₁

include V L in
/-- An operation whose value is a diagram closed by identity diagrams. -/
theorem wordValue_op {a b : ℕ} {g : Op a b} {T : KirbyDiagram (2 * a) (2 * b)}
    (hT : opValue H g = HandlebodyCat.ofDiagram T)
    (h : ∀ (l : ℕ) (x : Elem A FreeBPHopfCat.gen), l + a ≤ x.1 →
      O.op T (2 * l) (std x) = std (place l (powOp g) x)) :
    WordValue H O std (Word.op g) := by
  refine ⟨((idDiagram a).comp T).comp (idDiagram b), ?_, fun l x hl => ?_⟩
  · change _ = HandlebodyCat.tangle (opValue H g)
    rw [hT, KirbyTangleCat.homMk_comp, KirbyTangleCat.homMk_comp, Category.assoc]
    rfl
  · have := place_fst (k := l) (powOp g) hl
    rw [O.op_comp, O.op_comp, L.op_idDiagram a (shortChords_std V x hl), h l x hl,
      L.op_idDiagram b (shortChords_std V _ (by omega))]

variable (hH : H.HasStructureMaps HandlebodyCat.mulHandle HandlebodyCat.unitHandle
  HandlebodyCat.comulHandle HandlebodyCat.counitHandle HandlebodyCat.antipodeHandle
  HandlebodyCat.ribbonHandle HandlebodyCat.integralHandle HandlebodyCat.cointegralHandle)

include L V in
/-- The crossing of two handles acts as the braiding. -/
theorem wordValue_braid : WordValue H O std (Word.braid 1 1) := by
  refine ⟨(idDiagram 2).comp (KirbyDiagram.crossing 2 2), ?_, fun l x hl => ?_⟩
  · change _ = idClass 2 ≫ 𝟙 _ ≫ (β_ (KirbyTangleCat.mk 2) ⟨2⟩).hom ≫ 𝟙 _
    rw [Category.comp_id, Category.id_comp]
    rfl
  · rw [O.op_comp, L.op_idDiagram 2 (shortChords_std V x (by omega)), O.op_crossing]
    exact V.braiding x (by omega)

include hinv V L hH in
/-- Every morphism of the free category is read back from a diagram of its handlebody. -/
theorem readsBack {X Y : FreeBPHopfCat} (f : X ⟶ Y) : ReadsBack H O std f := by
  have hid := readsBack_id (H := H) L V hinv
  have hcomp := readsBack_comp (H := H) V hinv
  obtain ⟨hμ, hη, hΔ, hε, hS, hv, hlam, hLam⟩ := hH
  have unit : HoldsPlaced (ReadsBack H O std)
      (Presented.homMk ηw : (⟨0⟩ : FreeBPHopfCat) ⟶ ⟨1⟩) :=
    holdsPlaced_of_wordValue L V hinv (wordValue_op L V (T := KirbyDiagram.cup) hη
      fun l x hl => V.unit x (by omega))
  have ribbon : HoldsPlaced (ReadsBack H O std)
      (Presented.homMk vw : (⟨1⟩ : FreeBPHopfCat) ⟶ ⟨1⟩) :=
    holdsPlaced_of_wordValue L V hinv (wordValue_op L V
      (T := (KirbyDiagram.bundleKink true 1).tensor (KirbyDiagram.id 1)) hv
      fun l x hl => V.ribbon L x (by omega))
  have ribbonInv : HoldsPlaced (ReadsBack H O std)
      (Presented.homMk v'w : (⟨1⟩ : FreeBPHopfCat) ⟶ ⟨1⟩) :=
    holdsPlaced_inverse L V hinv ribbon (Presented.homMk_sound (.rel .ribbon_ribbonInv))
      (Presented.homMk_sound (.rel .ribbonInv_ribbon))
  have antipode : HoldsPlaced (ReadsBack H O std)
      (Presented.homMk Sw : (⟨1⟩ : FreeBPHopfCat) ⟶ ⟨1⟩) :=
    holdsPlaced_of_wordValue L V hinv (wordValue_op L V
      (T := (KirbyDiagram.crossing 1 1).comp
        ((KirbyDiagram.bundleKink true 1).tensor (KirbyDiagram.id 1))) hS
      fun l x hl => V.antipode L x (by omega))
  have comul : HoldsPlaced (ReadsBack H O std)
      (Presented.homMk Δw : (⟨1⟩ : FreeBPHopfCat) ⟶ ⟨2⟩) :=
    holdsPlaced_of_wordValue L V hinv (wordValue_op L V hΔ fun l x hl => by
      rw [L.op_comulDiagram (by rw [V.size_std]; omega) (V.mate_std x (by omega))]
      exact V.comul x (by omega))
  have hbraid := holdsPlaced_of_wordValue L V hinv (wordValue_braid L V (H := H))
  refine presented_induction (P := ReadsBack H O std) hid hcomp ?_ hbraid
    (holdsPlaced_inverse L V hinv hbraid
      (β_ (⟨1⟩ : FreeBPHopfCat) ⟨1⟩).hom_inv_id (β_ (⟨1⟩ : FreeBPHopfCat) ⟨1⟩).inv_hom_id) f
  intro a b g
  cases g with
  | mul =>
    exact holdsPlaced_of_wordValue L V hinv (wordValue_op L V hμ fun l x hl => V.mul x hl)
  | unit => exact unit
  | comul => exact comul
  | counit =>
    exact holdsPlaced_of_wordValue L V hinv (wordValue_op L V hε fun l x hl => by
      rw [L.op_counitDiagram (by rw [V.size_std]; omega) (V.mate_std x (by omega))]
      exact V.counit x hl)
  | antipode => exact antipode
  | antipodeInv =>
    exact holdsPlaced_inverse L V hinv antipode
      (Presented.homMk_sound (.rel .antipode_antipodeInv))
      (Presented.homMk_sound (.rel .antipodeInv_antipode))
  | integral =>
    exact holdsPlaced_of_wordValue L V hinv (wordValue_op L V (T := KirbyDiagram.cap) hlam
      fun l x hl => V.integral x hl)
  | cointegral =>
    exact holdsPlaced_of_wordValue L V hinv (wordValue_op L V hLam fun l x hl => by
      rw [L.op_cointegralDiagram (by rw [V.size_std]; omega)]
      exact V.cointegral x (by omega))
  | ribbon => exact ribbon
  | ribbonInv => exact ribbonInv
  | copairing =>
    rw [Presented.homMk_sound (.rel .copairing_eq)]
    simp only [Presented.homMk_comp, ← Presented.tensorHom_homMk, MonoidalCategory.tensorHom_def]
    exact holdsPlaced_comp hcomp unit (holdsPlaced_comp hcomp ribbonInv
      (holdsPlaced_comp hcomp comul (holdsPlaced_comp hcomp
        (holdsPlaced_whiskerRight _ ribbon)
        (holdsPlaced_whiskerLeft _ ribbon))))

end

/-- A semantics with the standard values that is invariant under 2-deformations makes the functor
to handlebodies faithful. -/
theorem handleFunctor_faithful {H : BPHopfObj HandlebodyCat.one}
    (hH : H.HasStructureMaps HandlebodyCat.mulHandle HandlebodyCat.unitHandle
      HandlebodyCat.comulHandle HandlebodyCat.counitHandle HandlebodyCat.antipodeHandle
      HandlebodyCat.ribbonHandle HandlebodyCat.integralHandle HandlebodyCat.cointegralHandle)
    (O : FreeBPHopfCat → LayeredOps.{0})
    (std : ∀ A : FreeBPHopfCat, Elem A FreeBPHopfCat.gen → (O A).St)
    (L : ∀ A, LayeredLaws (O A)) (V : ∀ A, StdValues (O A) (std A))
    (hinv : ∀ (A : FreeBPHopfCat) {a b : ℕ} {f g : KirbyDiagram a b},
      KirbyDiagram.TwoDeformation f g → (O A).Sem f g) :
    (handleFunctor H).Faithful where
  map_injective {X Y} f g h := by
    obtain ⟨T, hT⟩ : ∃ T : KirbyDiagram (2 * X.rank) (2 * Y.rank),
      KirbyTangleCat.homMk T = HandlebodyCat.tangle ((handleFunctor H).map f) :=
    KirbyTangleCat.homMk_surjective _
    have e₁ := readsBack (L X) (V X) (hinv X) hH f (𝟙 X) T hT
    have e₂ := readsBack (L X) (V X) (hinv X) hH g (𝟙 X) T (hT.trans (congrArg _ h))
    have e := (V X).injective (e₁.symm.trans e₂)
    rw [Category.id_comp, Category.id_comp] at e
    have e' := eq_of_heq (Sigma.mk.inj_iff.1 e).2
    exact (cancel_mono _).1 e'

end HandleCalculus.FreeBP
