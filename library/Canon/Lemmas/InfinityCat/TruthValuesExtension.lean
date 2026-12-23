/-
Extending maps to the truth values from a full part.
-/
import Canon.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.TruthValuesFunctorPoset

/-!
# Extending maps to the truth values from a full part

Let `K` be an `∞`-category over pointed finite sets.  A map from a full part of `K` to families of
propositions is extended to `K` by being true at a member when an edge sends a true member of an
object of the part to it.  This is the least map above the given one, so where it belongs to the
maps considered it is the left adjoint of restriction.

## Main definitions and results

* `InfinityCat.PropFam.Reach`: the extended valuation.
* `InfinityCat.PropFam.exists_extension`: the left adjoint of restriction.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace InfinityCat.PropFam

/-- What two arrows of a chain send on is sent by their composite. -/
theorem Sends.trans {n : ℕ} {T : ComposableArrows FinPtd.{u} n} {i j k : Fin (n + 1)} {a b c : ℕ}
    (h : Sends T i j a b) (h' : Sends T j k b c) : Sends T i k a c := by
  obtain ⟨ha, hb, hij, h⟩ := h
  obtain ⟨_, hc, hjk, h'⟩ := h'
  refine ⟨ha, hc, hij.trans hjk, ?_⟩
  exact (congrFun (T.map_comp (homOfLE hij) (homOfLE hjk)) _).trans
    ((congrArg (fun o => o.bind (T.map (homOfLE hjk))) h).trans h')

/-- What the composite of two arrows sends is sent on by both. -/
theorem Sends.exists_between {n : ℕ} {T : ComposableArrows FinPtd.{u} n} {i j k : Fin (n + 1)}
    (hij : i ≤ j) (hjk : j ≤ k) {a c : ℕ} (h : Sends T i k a c) :
    ∃ b, Sends T i j a b ∧ Sends T j k b c := by
  obtain ⟨ha, hc, _, h⟩ := h
  obtain ⟨b, hb, hb'⟩ := Option.bind_eq_some_iff.1
    ((congrFun (T.map_comp (homOfLE hij) (homOfLE hjk)) ⟨a, ha⟩).symm.trans h)
  exact ⟨b, ⟨ha, b.2, hij, hb⟩, b.2, hc, hjk, hb'⟩

variable {K : SSet.{u}} {p : K ⟶ NFin.{u}} {D : K.Subcomplex}

variable (p) in
/-- Where an edge sends a true member of an object of `D`. -/
def Reach (v : (D : SSet.{u}) _⦋0⦌ → ℕ → Prop) (y : K _⦋0⦌) (c : ℕ) : Prop :=
  ∃ (d : (D : SSet.{u}) _⦋0⦌) (e : K _⦋1⦌) (a : ℕ), K.δ 1 e = d.1 ∧ K.δ 0 e = y ∧
    Sends (p.app _ e) 0 1 a c ∧ v d a

/-- The first edge of a triangle. -/
theorem sends_δ_two (s : K _⦋2⦌) {a b : ℕ} :
    Sends (p.app _ (K.δ 2 s)) 0 1 a b ↔ Sends (p.app _ s) 0 1 a b := by
  rw [SSet.δ_naturality_apply]
  exact ⟨fun ⟨ha, hb, _, h⟩ => ⟨ha, hb, Fin.zero_le _, h⟩,
    fun ⟨ha, hb, _, h⟩ => ⟨ha, hb, Fin.zero_le _, h⟩⟩

/-- The long edge of a triangle. -/
theorem sends_δ_one (s : K _⦋2⦌) {a c : ℕ} :
    Sends (p.app _ (K.δ 1 s)) 0 1 a c ↔ Sends (p.app _ s) 0 2 a c := by
  rw [SSet.δ_naturality_apply]
  exact ⟨fun ⟨ha, hc, _, h⟩ => ⟨ha, hc, Fin.zero_le _, h⟩,
    fun ⟨ha, hc, _, h⟩ => ⟨ha, hc, Fin.zero_le _, h⟩⟩

/-- The last edge of a triangle. -/
theorem sends_δ_zero (s : K _⦋2⦌) {b c : ℕ} :
    Sends (p.app _ (K.δ 0 s)) 0 1 b c ↔ Sends (p.app _ s) 1 2 b c := by
  rw [SSet.δ_naturality_apply]
  exact ⟨fun ⟨hb, hc, _, h⟩ => ⟨hb, hc, by decide, h⟩,
    fun ⟨hb, hc, _, h⟩ => ⟨hb, hc, Fin.zero_le _, h⟩⟩

variable {v : (D : SSet.{u}) _⦋0⦌ → ℕ → Prop}

/-- What two edges send on is sent by a composite. -/
theorem exists_composite [Quasicategory K] {e e' : K _⦋1⦌} (h : K.δ 0 e = K.δ 1 e') {a b c : ℕ}
    (hab : Sends (p.app _ e) 0 1 a b) (hbc : Sends (p.app _ e') 0 1 b c) :
    ∃ g : K _⦋1⦌, K.δ 1 g = K.δ 1 e ∧ K.δ 0 g = K.δ 0 e' ∧ Sends (p.app _ g) 0 1 a c := by
  have := quasicategory₂_truncation (E := K)
  obtain ⟨⟨g, t⟩⟩ := Truncated.Quasicategory₂.fill21 (Edge.mk' e).toTruncated
    (Edge.mk e' h.symm rfl : Edge (K.δ 0 e) (K.δ 0 e')).toTruncated
  let s := Edge.CompStruct.ofTruncated (e₀₂ := Edge.ofTruncated g) t
  refine ⟨(Edge.ofTruncated g).edge, (Edge.ofTruncated g).src_eq, (Edge.ofTruncated g).tgt_eq, ?_⟩
  rw [show e = K.δ 2 s.simplex from s.d₂.symm, sends_δ_two] at hab
  rw [show e' = K.δ 0 s.simplex from s.d₀.symm, sends_δ_zero] at hbc
  rw [← s.d₁, sends_δ_one]
  exact hab.trans hbc

/-- The extended valuation is monotone. -/
theorem isMonotoneValuation_reach [Quasicategory K] : IsMonotoneValuation p (Reach p v) := by
  rintro e' b c hs ⟨d, e, a, h₁, h₀, hs', hv⟩
  obtain ⟨g, hg₁, hg₀, hg⟩ := exists_composite h₀ hs' hs
  exact ⟨d, g, a, hg₁.trans h₁, hg₀, hg, hv⟩

/-- A degenerate edge sends every member to itself. -/
theorem sends_σ (z : K _⦋0⦌) {a : ℕ} (ha : a < ((p.app _ z).obj 0).card) :
    Sends (p.app _ (K.σ 0 z)) 0 1 a a := by
  rw [SSet.σ_naturality_apply]
  exact ⟨ha, ha, Fin.zero_le _, congrFun ((p.app _ z).map_id 0) ⟨a, ha⟩⟩

/-- On a full part a monotone valuation is its extension. -/
theorem reach_iff {S : Set (K _⦋0⦌)} (hD : D = fullSubcomplex K S)
    (hv : IsMonotoneValuation (D.ι ≫ p) v) (d : (D : SSet.{u}) _⦋0⦌) {a : ℕ} :
    Reach p v d.1 a ↔ a < ((p.app _ d.1).obj 0).card ∧ v d a := by
  refine ⟨?_, fun ⟨ha, h⟩ => ⟨d, K.σ 0 d.1, a, δ_comp_σ_succ_apply (i := (0 : Fin 1)) _,
    δ_comp_σ_self_apply (i := (0 : Fin 1)) _, sends_σ d.1 ha, h⟩⟩
  rintro ⟨d', e, b, h₁, h₀, hs, h⟩
  subst hD
  let e' : (fullSubcomplex K S : SSet.{u}) _⦋1⦌ := ⟨e, mem_fullSubcomplex_of_edge (Edge.mk' e)
    (h₁ ▸ (vertex_mem_fullSubcomplex_iff _).1 d'.2) (h₀ ▸ (vertex_mem_fullSubcomplex_iff _).1 d.2)⟩
  have h₁' : (fullSubcomplex K S : SSet.{u}).δ 1 e' = d' := Subtype.ext h₁
  have h₀' : (fullSubcomplex K S : SSet.{u}).δ 0 e' = d := Subtype.ext h₀
  refine ⟨?_, h₀' ▸ hv e' b a hs (h₁'.symm ▸ h)⟩
  obtain ⟨-, ha, -⟩ := hs
  rw [← h₀, SSet.δ_naturality_apply]
  exact ha

/-- The extended valuation is the least monotone one above the given one. -/
theorem reach_le {w : K _⦋0⦌ → ℕ → Prop} (hw : IsMonotoneValuation p w)
    (h : ∀ d a, v d a → w d.1 a) {y : K _⦋0⦌} {c : ℕ} : Reach p v y c → w y c := by
  rintro ⟨d, e, a, h₁, rfl, hs, hv⟩
  exact hw e a c hs (h₁ ▸ h d a hv)

/-- What is reached grows with the values. -/
theorem Reach.mono {v' : (D : SSet.{u}) _⦋0⦌ → ℕ → Prop} {y : K _⦋0⦌} {c : ℕ}
    (h : Reach p v y c) (hv : ∀ d a, v d a → v' d a) : Reach p v' y c :=
  let ⟨d, e, a, h₁, h₀, hs, ha⟩ := h
  ⟨d, e, a, h₁, h₀, hs, hv d a ha⟩

/-- Only members are reached. -/
theorem lt_card_of_reach {y : K _⦋0⦌} {c : ℕ} : Reach p v y c → c < ((p.app _ y).obj 0).card := by
  rintro ⟨-, e, -, -, rfl, ⟨-, hc, -⟩, -⟩
  rw [SSet.δ_naturality_apply]
  exact hc

/-! ### Restrictions and units -/

section Unit

variable {K' : SSet.{u}} {T : ((ihom K).obj (nerve PropFam.{u})).Subcomplex}
  {T' : ((ihom K').obj (nerve PropFam.{u})).Subcomplex}

/-- The valuation of a restriction. -/
theorem valAt_restriction (j : K' ⟶ K) {R : (T : SSet.{u}) ⟶ (T' : SSet.{u})}
    (hR : R ≫ T'.ι = T.ι ≫ (MonoidalClosed.pre j).app (nerve PropFam.{u}))
    (F : (T : SSet.{u}) _⦋0⦌) (z : K' _⦋0⦌) (a : ℕ) :
    valAt (R.app _ F).1 z a ↔ valAt F.1 (j.app _ z) a := by
  have h : (R ≫ T'.ι).app (op ⦋0⦌) F =
      (T.ι ≫ (MonoidalClosed.pre j).app (nerve PropFam.{u})).app (op ⦋0⦌) F := by rw [hR]
  refine (iff_of_eq (congrArg (fun A => valAt A z a) h)).trans ?_
  change valOf ((homVertexEquiv _ _).symm (((MonoidalClosed.pre j).app _).app _ F.1)) z a ↔ _
  rw [homVertexEquiv_symm_pre_app]
  rfl

variable [Quasicategory (T : SSet.{u})] [Quasicategory (T' : SSet.{u})]

/-- Along the unit of an adjunction truth can only grow. -/
theorem valAt_unit (hT : T ≤ overMaps p)
    {L : (⟨(T : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨(T' : SSet.{u}), inferInstance⟩}
    {R : (⟨(T' : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨(T : SSet.{u}), inferInstance⟩}
    (adj : InfinityCat.Adjunction L R) (A : (T : SSet.{u}) _⦋0⦌) {x : K _⦋0⦌} {a : ℕ}
    (h : valAt A.1 x a) : valAt (R.hom.app _ (L.hom.app _ A)).1 x a := by
  let e : (K ⊗ ((T : SSet.{u}) ⊗ Δ[1])) _⦋1⦌ :=
    (K.σ 0 x, ((T : SSet.{u}).σ 0 A, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
  have hσ (S : SSet.{u}) (v : S _⦋0⦌) (m : Fin 2) : S.δ m (S.σ 0 v) = v := by
    fin_cases m
    exacts [δ_comp_σ_self_apply (i := (0 : Fin 1)) v, δ_comp_σ_succ_apply (i := (0 : Fin 1)) v]
  have hv (m i : Fin 2) (hmi : SimplexCategory.δ m = SimplexCategory.const ⦋0⦌ ⦋1⦌ i) :
      ((T : SSet.{u}) ⊗ Δ[1]).δ m e.2 = (A, SSet.stdSimplex.obj₀Equiv.symm i) :=
    Prod.ext (hσ _ A m) (SSet.stdSimplex.objEquiv.injective (by
      change SimplexCategory.δ m ≫ 𝟙 _ = _
      rw [Category.comp_id, hmi]
      rfl))
  have hmono := valAt_mono (p := p) (adj.unit ≫ T.ι)
    (by rintro n _ ⟨y, rfl⟩; exact hT _ (adj.unit.app n y).2) e a a
      (sends_σ x (lt_card_of_valAt (hT _ A.2) h))
  rw [hv 1 0 (by ext i; fin_cases i; rfl), hv 0 1 (by ext i; fin_cases i; rfl), hσ, hσ,
    ← InfinityCat.ι₀_app_zero, ← InfinityCat.ι₁_app_zero] at hmono
  have e₀ : (ι₀ ≫ adj.unit).app (op ⦋0⦌) A = A := by rw [adj.ι₀_unit]; rfl
  have e₁ : (ι₁ ≫ adj.unit).app (op ⦋0⦌) A = (L.hom ≫ R.hom).app (op ⦋0⦌) A := by rw [adj.ι₁_unit]
  change valAt (((ι₀ ≫ adj.unit).app (op ⦋0⦌) A).1) x a →
    valAt (((ι₁ ≫ adj.unit).app (op ⦋0⦌) A).1) x a at hmono
  rw [e₀, e₁] at hmono
  exact hmono h

end Unit

/-! ### The left adjoint of restriction -/

variable [Quasicategory K]
  {T : ((ihom (D : SSet.{u})).obj (nerve PropFam.{u})).Subcomplex}
  {P : Set (((ihom (D : SSet.{u})).obj (nerve PropFam.{u})) _⦋0⦌)}
  {T' : ((ihom K).obj (nerve PropFam.{u})).Subcomplex}
  {P' : Set (((ihom K).obj (nerve PropFam.{u})) _⦋0⦌)}
  [Quasicategory (T : SSet.{u})] [Quasicategory (T' : SSet.{u})]

/-- Where restrictions and extended valuations are among the maps considered, extension is left
adjoint to restriction, and gives back the map on the full part. -/
theorem exists_extension {S : Set (K _⦋0⦌)} (hD : D = fullSubcomplex K S)
    (hT : T = overMaps (D.ι ≫ p) ⊓ fullSubcomplex _ P)
    (hT' : T' = overMaps p ⊓ fullSubcomplex _ P')
    (hres : ∀ F : K ⟶ nerve PropFam.{u}, F ≫ proj = p → homVertexEquiv _ _ F ∈ P' →
      homVertexEquiv _ _ (D.ι ≫ F) ∈ P)
    (hext : ∀ A : (D : SSet.{u}) ⟶ nerve PropFam.{u},
      A ≫ proj = D.ι ≫ p → homVertexEquiv _ _ A ∈ P →
        homVertexEquiv _ _ (valuationMap p (Reach p (valOf A)) isMonotoneValuation_reach) ∈ P') :
    ∃ (G : (⟨(T : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨(T' : SSet.{u}), inferInstance⟩)
      (R : (⟨(T' : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨(T : SSet.{u}), inferInstance⟩),
      R.hom ≫ T.ι = T'.ι ≫ (MonoidalClosed.pre D.ι).app (nerve PropFam.{u}) ∧
      Nonempty (InfinityCat.Adjunction G R) ∧ G.hom ≫ R.hom = 𝟙 _ ∧
      ∀ (A : (T : SSet.{u}) _⦋0⦌) y c, valAt (G.hom.app _ A).1 y c ↔ Reach p (valAt A.1) y c := by
  let Φ := T'.ι ≫ (MonoidalClosed.pre D.ι).app (nerve PropFam.{u})
  have hle : T ≤ overMaps (D.ι ≫ p) := hT.le.trans inf_le_left
  have hle' : T' ≤ overMaps p := hT'.le.trans inf_le_left
  have hΦ : Subcomplex.range Φ ≤ T := by
    rw [hT]
    refine le_inf (range_le_overMaps Φ ?_) (range_le_fullSubcomplex Φ fun F => ?_)
    · rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre, whisker_exchange_assoc,
        ← MonoidalClosed.uncurry_eq, Category.assoc, uncurry_comp_proj T'.ι (by
          rintro n _ ⟨y, rfl⟩
          exact hle' _ y.2), whiskerRight_fst_assoc]
    · have h := hres _ (symm_comp_proj (hle' _ F.2)) (by
        rw [Equiv.apply_symm_apply]
        exact (vertex_mem_fullSubcomplex_iff _).1 (hT'.le _ F.2).2)
      rwa [← homVertexEquiv_symm_pre_app, Equiv.apply_symm_apply] at h
  obtain ⟨G, hG⟩ := exists_hom_valAt hT' (Y := (T : SSet.{u}))
    (fun A y c => Reach p (valAt A.1) y c)
    (fun e a c hac h => (isMonotoneValuation_reach e.1 a c hac h).mono fun d b hb => by
      have hd (m : Fin 2) : (D : SSet.{u}).δ m ((D : SSet.{u}).σ 0 d) = d := by
        fin_cases m
        exacts [δ_comp_σ_self_apply (i := (0 : Fin 1)) d, δ_comp_σ_succ_apply (i := (0 : Fin 1)) d]
      have := valAt_mono (p := D.ι ≫ p) T.ι (by rintro n _ ⟨y, rfl⟩; exact hle _ y.2)
        ((D : SSet.{u}).σ 0 d, e.2) b b
        (sends_σ d (lt_card_of_valAt (hle _ (T.toSSet.δ 1 e.2).2) hb))
      rw [hd, hd] at this
      exact this hb)
    (fun A => by
      refine ⟨⟨homVertexEquiv _ _ (valuationMap p (Reach p (valAt A.1)) isMonotoneValuation_reach),
        hT'.ge _ ⟨(vertex_mem_overMaps_iff _).2 rfl, (vertex_mem_fullSubcomplex_iff _).2
          (hext _ (symm_comp_proj (hle _ A.2)) ?_)⟩⟩, fun y c => ?_⟩
      · rw [Equiv.apply_symm_apply]
        exact (vertex_mem_fullSubcomplex_iff _).1 (hT.le _ A.2).2
      · exact valOf_valuationMap _ _ _ _)
  let R := Subcomplex.lift Φ hΦ
  have hR (F : (T' : SSet.{u}) _⦋0⦌) (d a) : valAt (R.app _ F).1 d a ↔ valAt F.1 d.1 a := Iff.rfl
  have hGv (A : (T : SSet.{u}) _⦋0⦌) (y c) :
      valAt (G.app _ A).1 y c ↔ Reach p (valAt A.1) y c :=
    (hG A y c).trans ⟨fun h => h.2, fun h => ⟨lt_card_of_reach h, h⟩⟩
  have hRG (A : (T : SSet.{u}) _⦋0⦌) (d a) :
      valAt (R.app _ (G.app _ A)).1 d a ↔ valAt A.1 d a :=
    (hR _ d a).trans ((hGv A d.1 a).trans ((reach_iff (v := valAt A.1) hD
      (isMonotoneValuation_valOf _ (symm_comp_proj (hle _ A.2))) d).trans
        ⟨fun h => h.2, fun h => ⟨lt_card_of_valAt (hle _ A.2) h, h⟩⟩))
  refine ⟨ObjectProperty.homMk G, ObjectProperty.homMk R, Subcomplex.lift_ι Φ hΦ, ?_,
    hom_ext_valAt hle fun A d a => hRG A d a, hGv⟩
  refine exists_adjunction hT hT' (ObjectProperty.homMk G)
    (ObjectProperty.homMk R) (fun A A' h y c hc => ?_) (fun F F' h z a hz => ?_)
    (fun A z a h => (hRG A z a).2 h) fun F y c hc => ?_
  · exact (hGv A' y c).2 (((hGv A y c).1 hc).mono h)
  · exact (hR F' z a).2 (h _ _ ((hR F z a).1 hz))
  · exact reach_le (w := valAt F.1) (isMonotoneValuation_valOf _ (symm_comp_proj (hle' _ F.2)))
      (fun d a h => (hR F d a).1 h) ((hGv _ y c).1 hc)

end InfinityCat.PropFam
