/-
Trades alone relate front boundary equivalent diagrams of one signature.
-/
import Canon.Kirby.SignedCobordismCategory
import Canon.Lemmas.Kirby.ClosedComponent
import Canon.Lemmas.Kirby.Handlebody.TradeFactor
import Canon.Lemmas.Kirby.TradedPair

/-!
# The kernel of the front boundary with signature

Front boundary equivalence allows 2-deformations, trades and blow-ups.  A blow-up adds an unknot
which floats out of the diagram, so equivalent diagrams are related by 2-deformations and trades once
as many separate framed unknots are added as their signatures differ.  Two unknots of opposite
framings are deleted by 2-deformations and a trade.  Hence front boundary equivalent diagrams of one
signature are related by 2-deformations and trades alone.

## Main results

* `Kirby.KirbyDiagram.FrontBoundaryEquiv.tradeEquiv_tensor_framedUnknots`: blow-ups as
  unknots beside the diagram.
* `Kirby.KirbyDiagram.tradeEquiv_iff`: trades alone mean front boundary equivalence with equal
  signatures.
* `Kirby.signedBoundaryFunctor_map_eq_iff_tradeEquiv`: the kernel of the functor to `3Cob^σ`.
* `Kirby.functor_map_rel_of_signedBoundary`, `Kirby.functor_map_eq_of_signedBoundary`: that kernel
  is the least one killing trades.
-/

open CategoryTheory MonoidalCategory

namespace Kirby

open KirbyTangleCat HandlebodyCat

namespace KirbyDiagram

namespace TradeEquiv

variable {a b : ℕ} {f g : KirbyDiagram a b}

/-- Trades keep the signature inside every larger diagram. -/
theorem signature_fill (h : TradeEquiv f g) :
    ∀ {A B : ℕ} (T : Context a b A B), (T.fill f).signature = (T.fill g).signature := by
  induction h with
  | deformation h => exact fun T => (T.fill_deformation h).signature_eq
  | symm _ ih => exact fun T => (ih T).symm
  | trans _ _ ih ih' => exact fun T => (ih T).trans (ih' T)
  | @comp_congr a b c f f' g g' _ _ ih ih' =>
    intro A B T
    have h₁ := ih (T.trans (.compAbove .hole g))
    have h₂ := ih' (T.trans (.compBelow f' .hole))
    simp only [Context.fill_trans, Context.fill] at h₁ h₂
    exact h₁.trans h₂
  | @tensor_congr a b c d f f' g g' _ _ ih ih' =>
    intro A B T
    have h₁ := ih (T.trans (.tensorRight .hole g))
    have h₂ := ih' (T.trans (.tensorLeft f' .hole))
    simp only [Context.fill_trans, Context.fill] at h₁ h₂
    exact h₁.trans h₂
  | trade n => exact fun T => (signature_fill_trade T).symm

end TradeEquiv

/-- A separate closed component in a context stands beside the context. -/
theorem tradeEquiv_fill_closed {A B : ℕ} (T : Context 0 0 A B) (u : KirbyDiagram 0 0) :
    TradeEquiv (T.fill u) ((T.fill (KirbyDiagram.id 0)).tensor u) :=
  .deformation (Quotient.exact (T.homMk_fill_closed u))

/-- Closed components beside a diagram group together. -/
theorem tradeEquiv_tensor_assoc {a b : ℕ} (f : KirbyDiagram a b) (u v : KirbyDiagram 0 0) :
    TradeEquiv ((f.tensor u).tensor v) (f.tensor (u.tensor v)) :=
  .deformation ((TwoDeformation.comp_id _).symm.trans
    ((TwoDeformation.tensor_assoc f u v).trans (TwoDeformation.id_comp _)))

/-- Two unknots of opposite framings are deleted by 2-deformations and a trade. -/
theorem tradeEquiv_framedUnknot_cancel (p : Bool) :
    TradeEquiv ((framedUnknot p).tensor (framedUnknot !p)) (KirbyDiagram.id 0) := by
  have h : TradeEquiv ((framedUnknot true).tensor (framedUnknot false)) (KirbyDiagram.id 0) := by
    obtain ⟨n, P, h, h'⟩ := exists_trade_framedUnknots
    exact (TradeEquiv.deformation h).trans
      (((TradeEquiv.trade n).symm.fill P).trans (.deformation h'))
  cases p
  · refine TradeEquiv.trans ?_ h
    refine (tradeEquiv_fill_closed (.tensorRight .hole (framedUnknot true))
      (framedUnknot false)).trans ?_
    exact .tensor_congr (.deformation ((TwoDeformation.comp_id _).symm.trans
      ((TwoDeformation.zero_tensor _).trans (TwoDeformation.id_comp _)))) (.refl _)
  · exact h

/-- So many unknots of framing `1`, or of framing `-1` for a negative count, side by side. -/
def framedUnknots : ℤ → KirbyDiagram 0 0
  | .ofNat n => (fun u => u.tensor (framedUnknot true))^[n] (KirbyDiagram.id 0)
  | .negSucc n => (fun u => u.tensor (framedUnknot false))^[n + 1] (KirbyDiagram.id 0)

/-- One more unknot shifts the count by its framing. -/
theorem framedUnknots_succ (k : ℤ) :
    TradeEquiv ((framedUnknots k).tensor (framedUnknot true)) (framedUnknots (k + 1)) := by
  rcases k with n | n
  · exact (congrArg (TradeEquiv ((framedUnknots n).tensor (framedUnknot true)))
      (Function.iterate_succ_apply' (fun u => KirbyDiagram.tensor u (framedUnknot true)) n
        (KirbyDiagram.id 0)).symm).mp (.refl _)
  · have e : framedUnknots (.negSucc n + 1) =
        (fun u => KirbyDiagram.tensor u (framedUnknot false))^[n] (KirbyDiagram.id 0) := by
      cases n <;> rfl
    rw [e, framedUnknots, Function.iterate_succ_apply']
    exact (tradeEquiv_tensor_assoc _ _ _).trans
      ((TradeEquiv.tensor_congr (.refl _) (tradeEquiv_framedUnknot_cancel false)).trans
        (.deformation (.tensor_zero _)))

/-- One unknot of framing `-1` lowers the count. -/
theorem framedUnknots_pred (k : ℤ) :
    TradeEquiv ((framedUnknots k).tensor (framedUnknot false)) (framedUnknots (k - 1)) := by
  have h := (framedUnknots_succ (k - 1)).symm
  rw [sub_add_cancel] at h
  exact (TradeEquiv.tensor_congr h (.refl _)).trans ((tradeEquiv_tensor_assoc _ _ _).trans
    ((TradeEquiv.tensor_congr (.refl _) (tradeEquiv_framedUnknot_cancel true)).trans
      (.deformation (.tensor_zero _))))

/-- Two counts of unknots side by side add up. -/
theorem framedUnknots_add (k l : ℤ) :
    TradeEquiv ((framedUnknots k).tensor (framedUnknots l)) (framedUnknots (k + l)) := by
  induction l using Int.induction_on with
  | zero => rw [Int.add_zero]; exact .deformation (.tensor_zero _)
  | succ n ih =>
    rw [← add_assoc]
    exact ((TradeEquiv.tensor_congr (.refl _) (framedUnknots_succ (n : ℤ)).symm).trans
      (tradeEquiv_tensor_assoc _ _ _).symm).trans
        ((TradeEquiv.tensor_congr ih (.refl _)).trans (framedUnknots_succ _))
  | pred n ih =>
    rw [← add_sub_assoc]
    exact ((TradeEquiv.tensor_congr (.refl _) (framedUnknots_pred (-(n : ℤ))).symm).trans
      (tradeEquiv_tensor_assoc _ _ _).symm).trans
        ((TradeEquiv.tensor_congr ih (.refl _)).trans (framedUnknots_pred _))

/-- Unknots beside a diagram add their count to the signature. -/
theorem signature_tensor_framedUnknots {a b : ℕ} (f : KirbyDiagram a b) (k : ℤ) :
    (f.tensor (framedUnknots k)).signature = f.signature + k := by
  have step : ∀ (l : ℤ) (p : Bool),
      ((f.tensor (framedUnknots l)).tensor (framedUnknot p)).signature =
        (f.tensor (framedUnknots l)).signature + if p then 1 else -1 := fun l p => by
    have h := signature_fill_framedUnknot
      (.tensorLeft (f.tensor (framedUnknots l)) .hole) p
    simp only [Context.fill] at h
    rw [h, (TwoDeformation.tensor_zero _).signature_eq]
  have key : ∀ {l m : ℤ} (p : Bool),
      TradeEquiv ((framedUnknots l).tensor (framedUnknot p)) (framedUnknots m) →
        (f.tensor (framedUnknots m)).signature =
          (f.tensor (framedUnknots l)).signature + if p then 1 else -1 := fun {l m} p h => by
    rw [← step l p]
    exact ((tradeEquiv_tensor_assoc f _ _).trans
      (.tensor_congr (.refl f) h)).signature_fill .hole |>.symm
  induction k using Int.induction_on with
  | zero =>
    rw [Int.add_zero]
    exact (TwoDeformation.tensor_zero f).signature_eq
  | succ n ih =>
    rw [key true (framedUnknots_succ (n : ℤ)), ih, if_pos rfl]
    ring
  | pred n ih =>
    rw [key false (framedUnknots_pred (-(n : ℤ))), ih, if_neg Bool.false_ne_true]
    ring

/-- Front boundary equivalent diagrams are related by 2-deformations and trades, inside every
larger diagram, once a number of framed unknots is added beside it. -/
theorem FrontBoundaryEquiv.exists_tradeEquiv_fill {a b : ℕ} {f g : KirbyDiagram a b}
    (h : FrontBoundaryEquiv f g) : ∃ k : ℤ, ∀ {A B : ℕ} (T : Context a b A B),
      TradeEquiv ((T.fill f).tensor (framedUnknots k)) (T.fill g) := by
  have glue : ∀ {A B : ℕ} {x y z : KirbyDiagram A B} {k l : ℤ},
      TradeEquiv (x.tensor (framedUnknots k)) y → TradeEquiv (y.tensor (framedUnknots l)) z →
        TradeEquiv (x.tensor (framedUnknots (k + l))) z := fun h h' =>
    ((TradeEquiv.tensor_congr (.refl _) (framedUnknots_add _ _).symm).trans
      (tradeEquiv_tensor_assoc _ _ _).symm).trans ((TradeEquiv.tensor_congr h (.refl _)).trans h')
  induction h with
  | deformation h =>
    exact ⟨0, fun T =>
      .deformation ((TwoDeformation.tensor_zero _).trans (T.fill_deformation h))⟩
  | symm _ ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨-k, fun T => ?_⟩
    refine (TradeEquiv.tensor_congr (hk T).symm (.refl _)).trans
      ((tradeEquiv_tensor_assoc _ _ _).trans
        ((TradeEquiv.tensor_congr (.refl _) (framedUnknots_add k (-k))).trans ?_))
    rw [add_neg_cancel]
    exact .deformation (.tensor_zero _)
  | trans _ _ ih ih' =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨l, hl⟩ := ih'
    exact ⟨k + l, fun T => glue (hk T) (hl T)⟩
  | @comp_congr a b c f f' g g' _ _ ih ih' =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨l, hl⟩ := ih'
    refine ⟨k + l, fun T => ?_⟩
    have h₁ := hk (T.trans (.compAbove .hole g))
    have h₂ := hl (T.trans (.compBelow f' .hole))
    simp only [Context.fill_trans, Context.fill] at h₁ h₂
    exact glue h₁ h₂
  | @tensor_congr a b c d f f' g g' _ _ ih ih' =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨l, hl⟩ := ih'
    refine ⟨k + l, fun T => ?_⟩
    have h₁ := hk (T.trans (.tensorRight .hole g))
    have h₂ := hl (T.trans (.tensorLeft f' .hole))
    simp only [Context.fill_trans, Context.fill] at h₁ h₂
    exact glue h₁ h₂
  | trade n =>
    exact ⟨0, fun T =>
      (TradeEquiv.deformation (.tensor_zero _)).trans ((TradeEquiv.trade n).fill T)⟩
  | blowUp p =>
    refine ⟨if p then -1 else 1, fun T => ?_⟩
    refine ((tradeEquiv_fill_closed T (framedUnknot p)).tensor_congr (.refl _)).trans
      ((tradeEquiv_tensor_assoc _ _ _).trans
        ((TradeEquiv.tensor_congr (.refl _) ?_).trans (.deformation (.tensor_zero _))))
    refine TradeEquiv.trans (.tensor_congr (.refl _) ?_) (tradeEquiv_framedUnknot_cancel p)
    exact .deformation (by
      cases p <;> exact (TwoDeformation.comp_id _).symm.trans
        ((TwoDeformation.zero_tensor _).trans (TwoDeformation.id_comp _)))

/-- Front boundary equivalent diagrams are related by 2-deformations and trades once the difference
of their signatures is added in separate framed unknots. -/
theorem FrontBoundaryEquiv.tradeEquiv_tensor_framedUnknots {a b : ℕ} {f g : KirbyDiagram a b}
    (h : FrontBoundaryEquiv f g) :
    TradeEquiv (f.tensor (framedUnknots (g.signature - f.signature))) g := by
  obtain ⟨k, hk⟩ := h.exists_tradeEquiv_fill
  have e : TradeEquiv (f.tensor (framedUnknots k)) g := hk .hole
  have hs : (f.tensor (framedUnknots k)).signature = g.signature := e.signature_fill .hole
  rw [signature_tensor_framedUnknots] at hs
  rwa [← hs, add_sub_cancel_left]

/-- Two diagrams are related by 2-deformations and trades alone exactly when they are front boundary
equivalent and have the same signature. -/
theorem tradeEquiv_iff {a b : ℕ} {f g : KirbyDiagram a b} :
    TradeEquiv f g ↔ FrontBoundaryEquiv f g ∧ f.signature = g.signature := by
  refine ⟨fun h => ⟨h.frontBoundaryEquiv, h.signature_fill .hole⟩, fun ⟨h, hs⟩ => ?_⟩
  have e := h.tradeEquiv_tensor_framedUnknots
  rw [hs, sub_self] at e
  exact (TradeEquiv.deformation (TwoDeformation.tensor_zero f).symm).trans e

/-- A single unknot of framing `±1` is no sequence of trades. -/
theorem not_tradeEquiv_framedUnknot (p : Bool) :
    ¬ TradeEquiv (framedUnknot p) (KirbyDiagram.id 0) := fun h => by
  have e := signature_fill_framedUnknot (Context.hole (a := 0) (b := 0)) p
  rw [h.signature_fill .hole] at e
  cases p <;> simp at e

end KirbyDiagram

open KirbyDiagram

/-- Two 2-handlebodies are one cobordism with signature exactly when their diagrams are related by
2-deformations and trades alone. -/
theorem signedBoundaryFunctor_map_eq_iff_tradeEquiv {X Y : HandlebodyCat} {W W' : X ⟶ Y}
    {D D' : KirbyDiagram (2 * X.genus) (2 * Y.genus)} (hD : tangle W = homMk D)
    (hD' : tangle W' = homMk D') :
    signedBoundaryFunctor.map W = signedBoundaryFunctor.map W' ↔ TradeEquiv D D' := by
  refine (CategoryTheory.Quotient.functor_map_eq_iff tradeRel W W').trans ?_
  rw [tradeRel, hD, hD']
  exact tradeRel_homMk D D'

/-- Trades relate two 2-handlebodies exactly when these are front boundary equivalent and have the
same signature. -/
theorem tradeRel_iff {X Y : HandlebodyCat} (W W' : X ⟶ Y) :
    tradeRel W W' ↔ boundaryRel W W' ∧ signature W = signature W' := by
  obtain ⟨D, hD⟩ := homMk_surjective (tangle W)
  obtain ⟨D', hD'⟩ := homMk_surjective (tangle W')
  rw [boundaryRel, tradeRel, signature_ofTangle hD.symm, signature_ofTangle hD'.symm,
    ← hD, ← hD', tradeRel_homMk, tradeEquiv_iff, frontBoundaryRel_homMk]

/-- A morphism of `3Cob^σ` is a 2-handlebody up to front boundary equivalence, with its
signature. -/
theorem signedBoundaryFunctor_map_eq_iff {X Y : HandlebodyCat} (W W' : X ⟶ Y) :
    signedBoundaryFunctor.map W = signedBoundaryFunctor.map W' ↔
      boundaryRel W W' ∧ signature W = signature W' :=
  (CategoryTheory.Quotient.functor_map_eq_iff tradeRel W W').trans (tradeRel_iff W W')

/-- Let a functor on 2-handlebodies take the two sides of every trade, in whatever diagram it is
made, to morphisms that an equivalence relation identifies.  Then so it does with two 2-handlebodies
that are one cobordism with signature. -/
theorem functor_map_rel_of_signedBoundary {C : Type*} [Category C] (J : HandlebodyCat ⥤ C)
    {r : HomRel C} (hr : ∀ X Y, _root_.Equivalence (@r X Y))
    (htrade : ∀ (n : ℕ) {g h : ℕ} (T : Context n n (2 * g) (2 * h)),
      r (J.map (ofDiagram (T.fill (ring n)))) (J.map (ofDiagram (T.fill (meridianCircle n)))))
    {X Y : HandlebodyCat} {W W' : X ⟶ Y}
    (h : signedBoundaryFunctor.map W = signedBoundaryFunctor.map W') :
    r (J.map W) (J.map W') := by
  have main : ∀ {a b : ℕ} {f f' : KirbyDiagram a b}, TradeEquiv f f' →
      ∀ {g h : ℕ} (T : Context a b (2 * g) (2 * h)),
        r (J.map (ofDiagram (T.fill f))) (J.map (ofDiagram (T.fill f'))) := by
    intro a b f f' hf
    induction hf with
    | deformation hd =>
      intro g h T
      rw [show ofDiagram (T.fill _) = ofDiagram (T.fill _) from HandlebodyCat.hom_ext
        (congrArg (fun t => idClass _ ≫ t ≫ idClass _) (homMk_sound (T.fill_deformation hd)))]
      exact (hr _ _).refl _
    | symm _ ih => exact fun T => (hr _ _).symm (ih T)
    | trans _ _ ih ih' => exact fun T => (hr _ _).trans (ih T) (ih' T)
    | @comp_congr a b c f f' g g' _ _ ih ih' =>
      intro A B T
      have h₁ := ih (T.trans (.compAbove .hole g))
      have h₂ := ih' (T.trans (.compBelow f' .hole))
      simp only [Context.fill_trans, Context.fill] at h₁ h₂
      exact (hr _ _).trans h₁ h₂
    | @tensor_congr a b c d f f' g g' _ _ ih ih' =>
      intro A B T
      have h₁ := ih (T.trans (.tensorRight .hole g))
      have h₂ := ih' (T.trans (.tensorLeft f' .hole))
      simp only [Context.fill_trans, Context.fill] at h₁ h₂
      exact (hr _ _).trans h₁ h₂
    | trade n => exact fun T => htrade n T
  obtain ⟨D, hD⟩ := homMk_surjective (tangle W)
  obtain ⟨D', hD'⟩ := homMk_surjective (tangle W')
  have e := main ((signedBoundaryFunctor_map_eq_iff_tradeEquiv hD.symm hD'.symm).1 h)
    (g := X.genus) (h := Y.genus) Context.hole
  have hV : ∀ (V : X ⟶ Y) (E : KirbyDiagram (2 * X.genus) (2 * Y.genus)),
      homMk E = tangle V → ofDiagram E = V := fun V E hE => HandlebodyCat.hom_ext (by
    change idClass _ ≫ homMk E ≫ idClass _ = _
    rw [hE, tangle_comp_idClass, idClass_comp_tangle])
  simp only [Context.fill, hV W D hD, hV W' D' hD'] at e
  exact e

/-- A functor on 2-handlebodies that does not see trades, in whatever diagram they are made,
depends on the cobordism with signature only. -/
theorem functor_map_eq_of_signedBoundary {C : Type*} [Category C] (J : HandlebodyCat ⥤ C)
    (htrade : ∀ (n : ℕ) {g h : ℕ} (T : Context n n (2 * g) (2 * h)),
      J.map (ofDiagram (T.fill (ring n))) = J.map (ofDiagram (T.fill (meridianCircle n))))
    {X Y : HandlebodyCat} {W W' : X ⟶ Y}
    (h : signedBoundaryFunctor.map W = signedBoundaryFunctor.map W') : J.map W = J.map W' :=
  functor_map_rel_of_signedBoundary J (r := fun _ _ => Eq) (fun _ _ => eq_equivalence) htrade h

end Kirby
