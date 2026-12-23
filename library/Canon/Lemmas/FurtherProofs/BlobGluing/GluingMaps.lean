/-
Gluing maps of blob complexes are unique, natural and associative.
-/
import Canon.Lemmas.StatementNotions.ChainPairing.Associativity
import Canon.Lemmas.StatementNotions.PLFields.Pieces
import Canon.StatementNotions.PLBlobCategory

/-!
# Gluing maps of blob complexes

A gluing map is determined by the embeddings of the two pieces: its value on two fields with
labelled blobs is the glued field with the blobs of both.  Hence gluing maps are unique, natural and
associative.

## Main results

* `PLBlob.LocalRelations.IsGluingMap.exists_chain`: the values of a gluing map.
* `PLBlob.LocalRelations.IsGluingMap.natural`, `PLBlob.LocalRelations.IsGluingMap.assoc`,
  `PLBlob.LocalRelations.IsGluingMap.unique`.
* `PLBlob.LocalRelations.exists_isGluingMap`: existence, for two pieces that cover a manifold.
-/

open Set Function PLTopology CategoryTheory MonoidalCategory

universe w

noncomputable section

namespace PLBlob

section

variable {n : ℕ} {S : SystemOfFields (n + 1)} {P D W : Manifold (n + 1)} {q : P → D} {p : D → W}

theorem Blob.map_push_push (hp : IsPart p) (hq : IsPart q) (b : Blob P) :
    ((b.push hq).push hp).map ∘ (b.pushHomeo hq).trans ((b.push hq).pushHomeo hp) =
      (p ∘ q) ∘ b.map := by
  have h := congrArg (· ∘ b.pushHomeo hq) (map_comp_pushHomeo hp (b.push hq))
  exact h.trans (congrArg (p ∘ ·) (map_comp_pushHomeo hq b))

theorem Blob.push_push_congr {D' : Manifold (n + 1)} {q' : P → D'} {p' : D' → W} (hp : IsPart p)
    (hq : IsPart q) (hp' : IsPart p') (hq' : IsPart q') (h : p ∘ q = p' ∘ q') (b : Blob P) :
    (b.push hq).push hp = (b.push hq').push hp' := by
  rw [push_push, push_push]
  congr

namespace SystemOfFields

variable {K : Type w} [AddCommMonoid K]

/-- The labels of the blobs of a part of a part. -/
theorem pushLabels_comp (hp : IsPart p) (hq : IsPart q) (v : ∀ b : Blob P, S.Field b.ball →₀ K) :
    S.pushLabels p (S.pushLabels q v) = S.pushLabels (p ∘ q) v := by
  funext c
  by_cases hc : ∃ b : Blob P, b.push (hp.comp hq) = c
  · obtain ⟨b, rfl⟩ := hc
    have e := Blob.push_push hp hq b
    rw [← e, pushLabels_push hp, pushLabels_push hq, ← Finsupp.mapDomain_comp,
      pushLabels_eq (hp.comp hq) _ (Blob.map_push_push hp hq b)]
    exact congrArg (fun f => Finsupp.mapDomain f (v b)) (funext fun x => (S.map_trans _ _ x).symm)
  · rw [pushLabels_eq_zero (hp.comp hq) fun b hb => hc ⟨b, hb⟩]
    by_cases hc' : ∃ b : Blob D, b.push hp = c
    · obtain ⟨b, rfl⟩ := hc'
      rw [pushLabels_push hp, pushLabels_eq_zero hq, Finsupp.mapDomain_zero]
      rintro b' rfl
      exact hc ⟨b', (Blob.push_push hp hq b').symm⟩
    · exact pushLabels_eq_zero hp fun b hb => hc' ⟨b, hb⟩

theorem pushLabels_add (hp : IsPart p) (v v' : ∀ b : Blob D, S.Field b.ball →₀ K) :
    (S.pushLabels p fun b => v b + v' b) =
      fun c => S.pushLabels p v c + S.pushLabels p v' c := by
  funext c
  by_cases hc : ∃ b : Blob D, b.push hp = c
  · obtain ⟨b, rfl⟩ := hc
    rw [pushLabels_push hp, pushLabels_push hp, pushLabels_push hp, Finsupp.mapDomain_add]
  · have h (b : Blob D) (hb : b.push hp = c) : False := hc ⟨b, hb⟩
    rw [pushLabels_eq_zero hp h, pushLabels_eq_zero hp h, pushLabels_eq_zero hp h, add_zero]

end SystemOfFields

end

namespace LocalRelations

open SystemOfFields SignedTuples FieldTheoryResults.BlobAction

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] {U : LocalRelations S K}

theorem mem_entries_pushEmb {X W : Manifold (n + 1)} (h : GluingSequence X W) {m : ℕ}
    (B : Fin m ↪ Blob X) (b : Blob W) :
    b ∈ entries (B.trans (pushEmb h)) ↔ ∃ a ∈ entries B, a.push h.isPart_proj = b := by
  rw [entries, ← Finset.map_map, mem_map_pushEmb]

section Gluing

variable {X X' W : Manifold (n + 1)} {C : Set (S.Field X.boundary)} {C' : Set (S.Field X'.boundary)}
  {D : Set (S.Field W.boundary)} {i : X → W} {i' : X' → W}
  {m : U.blobComplex C ⊗ U.blobComplex C' ⟶ U.blobComplex D}

/-- A gluing map is the map of a disjoint union, followed by the map of a gluing. -/
theorem IsGluingMap.exists_eq_comp (hm : U.IsGluingMap i i' m) :
    ∃ (Z : Manifold (n + 1)) (u : X → Z) (u' : X' → Z) (hu : Manifold.IsSum u u')
      (h : GluingSequence Z W) (E : Set (S.Field Z.boundary)) (hE : _) (hD : _),
      h.proj ∘ u = i ∧ h.proj ∘ u' = i' ∧ m = U.sum (C'' := E) hu hE ≫ U.push h hD := by
  obtain ⟨Z, u, u', g, E, s, f, hi, hi', hs, hf, rfl⟩ := hm
  have hE (x y z) (hxz : S.Restricts u z x) (hyz : S.Restricts u' z y) (hx : S.bd x ∈ C)
      (hy : S.bd y ∈ C') : S.bd z ∈ E := by
    obtain ⟨-, z', -, ⟨hx', hy', hz⟩, -⟩ := hs.2 0 0 .ofIsEmpty .ofIsEmpty x 0 y 0
      (isDiagram_empty (by simp) hx) (isDiagram_empty (by simp) hy)
    exact S.eq_of_restricts_summands hs.1 hxz hyz hx' hy' ▸ hz
  have hD (z) (hz : S.bd z ∈ E) : ∃ w, S.Splits (.glue g (.homeo (.refl _))) w z ∧ S.bd w ∈ D := by
    obtain ⟨-, w, -, hw, -⟩ := hf 0 .ofIsEmpty z 0 (isDiagram_empty (by simp) hz)
    exact ⟨w, hw⟩
  exact ⟨Z, u, u', hs.1, _, E, hE, hD, hi, hi', congrArg₂ (· ≫ ·)
    ((U.existsUnique_isSumMap hs.1 hE).unique hs (U.isSumMap_sum hs.1 hE))
    ((U.existsUnique_isPushMap _ hD).unique hf (U.isPushMap_push _ hD))⟩

namespace IsGluingMap

variable (hm : U.IsGluingMap i i' m)
include hm

theorem isPart_left : IsPart i := by
  obtain ⟨Z, u, u', hu, h, E, hE, hD, rfl, rfl, -⟩ := hm.exists_eq_comp
  exact h.isPart_proj.comp hu.isPart

theorem isPart_right : IsPart i' := by
  obtain ⟨Z, u, u', hu, h, E, hE, hD, rfl, rfl, -⟩ := hm.exists_eq_comp
  exact h.isPart_proj.comp (IsSum.symm hu).isPart

theorem mem_or_mem (w : W) : w ∈ range i ∨ w ∈ range i' := by
  obtain ⟨Z, u, u', hu, h, E, hE, hD, rfl, rfl, -⟩ := hm.exists_eq_comp
  obtain ⟨z, rfl⟩ := h.proj_surjective w
  exact (IsSum.exists_left_or_right hu z).imp (fun ⟨x, hx⟩ => ⟨x, congrArg h.proj hx⟩)
    fun ⟨x, hx⟩ => ⟨x, congrArg h.proj hx⟩

/-- The value of a gluing map on diagrams. -/
theorem exists_chain {p q N : ℕ} (hpq : p + q = N) {B : Fin p ↪ Blob X} {B' : Fin q ↪ Blob X'}
    {x v y u} (hx : U.IsDiagram C (entries B) x v) (hy : U.IsDiagram C' (entries B') y u) :
    ∃ (A : Fin N ↪ Blob W) (w : S.Field W), S.Restricts i w x ∧ S.Restricts i' w y ∧
      (∀ a, A (places hpq (.inl a)) = (B a).push hm.isPart_left) ∧
      (∀ a, A (places hpq (.inr a)) = (B' a).push hm.isPart_right) ∧
      U.IsDiagram D (entries A) w (fun c => S.pushLabels i v c + S.pushLabels i' u c) ∧
      pairing m hpq (U.chain C B x v) (U.chain C' B' y u) =
        U.chain D A w fun c => S.pushLabels i v c + S.pushLabels i' u c := by
  obtain ⟨Z, s, s', hs, h, E, hE, hD, rfl, rfl, rfl⟩ := hm.exists_eq_comp
  obtain ⟨z, hxz, hyz⟩ := S.exists_sum hs x y
  obtain ⟨w, hw, hwD⟩ := hD z (hE x y z hxz hyz hx.1.2 hy.1.2)
  have hz := isDiagram_union (R := entries (append (Blob.sumEmb hs) hpq B B')) hs hE
    (fun b => by rw [entries_append, mem_join_sumEmb]) hx hy hxz hyz
  have e : (fun c => S.pushLabels (h.proj ∘ s) v c + S.pushLabels (h.proj ∘ s') u c) =
      S.pushLabels h.proj fun c => S.pushLabels s v c + S.pushLabels s' u c := by
    rw [pushLabels_add h.isPart_proj, pushLabels_comp h.isPart_proj hs.isPart,
      pushLabels_comp h.isPart_proj (IsSum.symm hs).isPart]
  refine ⟨(append (Blob.sumEmb hs) hpq B B').trans (pushEmb h), w,
    S.restricts_comp hw.restricts_proj hxz, S.restricts_comp hw.restricts_proj hyz, fun a => ?_,
    fun a => ?_, ?_, ?_⟩
  · rw [Embedding.trans_apply, append_places]
    exact Blob.push_push h.isPart_proj hs.isPart (B a)
  · rw [Embedding.trans_apply, append_places]
    exact Blob.push_push h.isPart_proj (IsSum.symm hs).isPart (B' a)
  · rw [e]
    exact isDiagram_push hD (mem_entries_pushEmb h _) hz hw
  · rw [pairing_comp, U.pairing_sum_chain hs hE hpq hx hy hxz hyz, e]
    exact U.push_chain h hD hz hw

end IsGluingMap

/-- Gluing maps are natural. -/
theorem IsGluingMap.natural (hm : U.IsGluingMap i i' m) {X₁ X₁' W₁ : Manifold (n + 1)}
    {C₁ : Set (S.Field X₁.boundary)} {C₁' : Set (S.Field X₁'.boundary)}
    {D₁ : Set (S.Field W₁.boundary)} {i₁ : X₁ → W₁} {i₁' : X₁' → W₁}
    {m₁ : U.blobComplex C₁ ⊗ U.blobComplex C₁' ⟶ U.blobComplex D₁} (hm₁ : U.IsGluingMap i₁ i₁' m₁)
    {f : GluingSequence X X₁} {g : GluingSequence X' X₁'} {e : GluingSequence W W₁}
    (hf : e.proj ∘ i = i₁ ∘ f.proj) (hg : e.proj ∘ i' = i₁' ∘ g.proj) (hC hC' hD) :
    m ≫ U.push e (C := D) (C' := D₁) hD =
      (U.push f (C := C) (C' := C₁) hC ⊗ₘ U.push g (C := C') (C' := C₁') hC') ≫ m₁ := by
  refine tensor_hom_ext fun {p q} B B' x v y u hx hy => ?_
  obtain ⟨x₁, hx₁, hx₁'⟩ := hC x hx.1.2
  obtain ⟨y₁, hy₁, hy₁'⟩ := hC' y hy.1.2
  obtain ⟨A, w, hwx, hwy, hA, hA', hw, h⟩ := hm.exists_chain rfl hx hy
  obtain ⟨A₁, w₁, hwx₁, hwy₁, hA₁, hA₁', hw₁, h₁⟩ := hm₁.exists_chain rfl
    (isDiagram_push hC (mem_entries_pushEmb f B) hx hx₁)
    (isDiagram_push hC' (mem_entries_pushEmb g B') hy hy₁)
  obtain ⟨w', hw', hwD⟩ := hD w hw.1.2
  rw [pairing_comp, pairing_tensorHom, h, U.push_chain f hC hx hx₁, U.push_chain g hC' hy hy₁,
    U.push_chain e hD hw hw', h₁, pushLabels_add e.isPart_proj,
    pushLabels_comp e.isPart_proj hm.isPart_left, pushLabels_comp e.isPart_proj hm.isPart_right,
    pushLabels_comp hm₁.isPart_left f.isPart_proj, pushLabels_comp hm₁.isPart_right g.isPart_proj,
    hf, hg]
  congr 1
  · refine DFunLike.ext _ _ fun k => ?_
    obtain ⟨k | k, rfl⟩ := (places rfl).surjective k
    · rw [hA₁, Embedding.trans_apply, hA]
      exact Blob.push_push_congr e.isPart_proj hm.isPart_left hm₁.isPart_left f.isPart_proj hf _
    · rw [hA₁', Embedding.trans_apply, hA']
      exact Blob.push_push_congr e.isPart_proj hm.isPart_right hm₁.isPart_right g.isPart_proj hg _
  · refine eq_of_restricts₂ (fun z => ?_) (S.restricts_comp hw'.restricts_proj hwx)
      (S.restricts_comp hw'.restricts_proj hwy) (hf ▸ S.restricts_comp hwx₁ hx₁.restricts_proj)
      (hg ▸ S.restricts_comp hwy₁ hy₁.restricts_proj)
    obtain ⟨z, rfl⟩ := e.proj_surjective z
    exact (hm.mem_or_mem z).imp (fun ⟨x, hx⟩ => ⟨x, congrArg e.proj hx⟩)
      fun ⟨x, hx⟩ => ⟨x, congrArg e.proj hx⟩

/-- Gluing maps are unique. -/
theorem IsGluingMap.unique (hm : U.IsGluingMap i i' m)
    {m' : U.blobComplex C ⊗ U.blobComplex C' ⟶ U.blobComplex D} (hm' : U.IsGluingMap i i' m') :
    m = m' := by
  have h {V : Manifold (n + 1)} (E : Set (S.Field V.boundary)) (x) (hx : S.bd x ∈ E) :
      ∃ w, S.Splits (.homeo (.refl _)) w x ∧ S.bd w ∈ E := ⟨x, S.restricts_id x, hx⟩
  have := hm.natural hm' (f := .homeo (.refl _)) (g := .homeo (.refl _)) (e := .homeo (.refl _))
    rfl rfl (h C) (h C') (h D)
  rwa [push_eq_id rfl, push_eq_id rfl, push_eq_id rfl, Category.comp_id, id_tensorHom_id,
    Category.id_comp] at this

end Gluing

section Assoc

variable {X₁ X₂ X₃ X₁₂ X₂₃ W : Manifold (n + 1)} {C₁ : Set (S.Field X₁.boundary)}
  {C₂ : Set (S.Field X₂.boundary)} {C₃ : Set (S.Field X₃.boundary)}
  {C₁₂ : Set (S.Field X₁₂.boundary)} {C₂₃ : Set (S.Field X₂₃.boundary)}
  {D : Set (S.Field W.boundary)} {i₁ : X₁ → X₁₂} {i₂ : X₂ → X₁₂} {i₁₂ : X₁₂ → W} {i₃ : X₃ → W}
  {j₂ : X₂ → X₂₃} {j₃ : X₃ → X₂₃} {j₁ : X₁ → W} {j₂₃ : X₂₃ → W}
  {f : U.blobComplex C₁ ⊗ U.blobComplex C₂ ⟶ U.blobComplex C₁₂}
  {f' : U.blobComplex C₁₂ ⊗ U.blobComplex C₃ ⟶ U.blobComplex D}
  {g : U.blobComplex C₂ ⊗ U.blobComplex C₃ ⟶ U.blobComplex C₂₃}
  {g' : U.blobComplex C₁ ⊗ U.blobComplex C₂₃ ⟶ U.blobComplex D}

/-- Gluing maps are associative. -/
theorem IsGluingMap.assoc (hf : U.IsGluingMap i₁ i₂ f) (hf' : U.IsGluingMap i₁₂ i₃ f')
    (hg : U.IsGluingMap j₂ j₃ g) (hg' : U.IsGluingMap j₁ j₂₃ g') (h₁ : i₁₂ ∘ i₁ = j₁)
    (h₂ : i₁₂ ∘ i₂ = j₂₃ ∘ j₂) (h₃ : i₃ = j₂₃ ∘ j₃) :
    f ▷ _ ≫ f' = (α_ _ _ _).hom ≫ _ ◁ g ≫ g' := by
  subst h₁ h₃
  refine (StatementNotions.ChainPairing.assoc_iff _ _ _ _).2 fun {p q r N} h h' c₁ c₂ c₃ => ?_
  let F := (pairing f (rfl : p + q = p + q)).compr₂ (pairing f' h)
  let G := (LinearMap.llcomp K _ _ _).flip (pairing g (rfl : q + r = q + r)) ∘ₗ
    LinearMap.llcomp K _ _ _ ∘ₗ pairing g' h'
  suffices e : F = G from congr($e c₁ c₂ c₃)
  refine chains_hom_ext fun B₁ x₁ v₁ hx₁ => chains_hom_ext fun B₂ x₂ v₂ hx₂ =>
    chains_hom_ext fun B₃ x₃ v₃ hx₃ => ?_
  obtain ⟨A, w, hw₁, hw₂, hA₁, hA₂, hw, e⟩ := hf.exists_chain rfl hx₁ hx₂
  obtain ⟨A', z, hzw, hz₃, hA', hA₃, hz, e'⟩ := hf'.exists_chain h hw hx₃
  obtain ⟨B, y, hy₂, hy₃, hB₂, hB₃, hy, d⟩ := hg.exists_chain rfl hx₂ hx₃
  obtain ⟨B', z', hz₁, hzy, hB₁, hB', hz', d'⟩ := hg'.exists_chain h' hx₁ hy
  change pairing f' h (pairing f rfl _ _) _ = pairing g' h' _ (pairing g rfl _ _)
  rw [e, e', d, d', pushLabels_add hf'.isPart_left, pushLabels_add hg'.isPart_right,
    pushLabels_comp hf'.isPart_left hf.isPart_left, pushLabels_comp hf'.isPart_left hf.isPart_right,
    pushLabels_comp hg'.isPart_right hg.isPart_left,
    pushLabels_comp hg'.isPart_right hg.isPart_right, h₂]
  congr 1
  · refine DFunLike.ext _ _ fun k => ?_
    obtain ⟨k | k, rfl⟩ := (places h).surjective k
    · obtain ⟨k | k, rfl⟩ := (places rfl).surjective k
      · rw [hA', hA₁, show places h (.inl (places rfl (.inl k))) = places h' (.inl k) from
          Fin.ext rfl, hB₁]
        exact Blob.push_push hf'.isPart_left hf.isPart_left _
      · rw [hA', hA₂, show places h (.inl (places rfl (.inr k))) =
          places h' (.inr (places rfl (.inl k))) from Fin.ext rfl, hB', hB₂]
        exact Blob.push_push_congr hf'.isPart_left hf.isPart_right hg'.isPart_right
          hg.isPart_left h₂ _
    · rw [hA₃, show places h (.inr k) = places h' (.inr (places rfl (.inr k))) from
        Fin.ext (add_assoc p q k), hB', hB₃]
      exact (Blob.push_push hg'.isPart_right hg.isPart_right _).symm
  · refine eq_of_restricts₃ (fun t => ?_) (S.restricts_comp hzw hw₁) (S.restricts_comp hzw hw₂) hz₃
      hz₁ (h₂ ▸ S.restricts_comp hzy hy₂) (S.restricts_comp hzy hy₃)
    rcases hf'.mem_or_mem t with ⟨t, rfl⟩ | ht
    · exact (hf.mem_or_mem t).imp (fun ⟨x, hx⟩ => ⟨x, congrArg i₁₂ hx⟩)
        fun ⟨x, hx⟩ => .inl ⟨x, congrArg i₁₂ hx⟩
    · exact .inr (.inr ht)
  · exact funext fun c => add_assoc _ _ _

end Assoc

section Cover

variable {X X' W : Manifold (n + 1)} {N : Manifold n} {a : X → W} {b : X' → W}
  {e : N → X.boundary} {e' : N → X'.boundary} {C : Set (S.Field X.boundary)}
  {C' : Set (S.Field X'.boundary)} {D : Set (S.Field W.boundary)}

variable (U) in
/-- Two pieces that cover a manifold have a gluing map, if fields on them agree where they meet. -/
theorem exists_isGluingMap (h : IsCover a b e e')
    (hC : ∀ x y, S.bd x ∈ C → S.bd y ∈ C' →
      ∃ z, S.Restricts (X.incl ∘ e) x z ∧ S.Restricts (X'.incl ∘ e') y z)
    (hD : ∀ w x y, S.Restricts a w x → S.Restricts b w y → S.bd x ∈ C → S.bd y ∈ C' →
      S.bd w ∈ D) : ∃ m : U.blobComplex C ⊗ U.blobComplex C' ⟶ U.blobComplex D,
        U.IsGluingMap a b m := by
  obtain ⟨Z, i, j, hij⟩ := exists_isSum X X'
  let g := gluingOfCover hij h
  have hi : g.proj ∘ i = a := funext (gluingOfCover_proj_left hij h)
  have hj : g.proj ∘ j = b := funext (gluingOfCover_proj_right hij h)
  let E : Set (S.Field Z.boundary) :=
    {c | ∃ z, S.bd z = c ∧ ∃ w, S.Splits (.glue g (.homeo (.refl _))) w z ∧ S.bd w ∈ D}
  have hE (x y z) (hxz : S.Restricts i z x) (hyz : S.Restricts j z y) (hx : S.bd x ∈ C)
      (hy : S.bd y ∈ C') : S.bd z ∈ E := by
    obtain ⟨t, ht, ht'⟩ := hC x y hx hy
    have h₁ : S.Restricts (i ∘ X.incl ∘ e) z t := S.restricts_comp hxz ht
    have h₂ : S.Restricts (j ∘ X'.incl ∘ e') z t := S.restricts_comp hyz ht'
    obtain ⟨w, hw⟩ := S.exists_glue g z t h₁ h₂
    exact ⟨z, rfl, w, ⟨w, S.restricts_id w, hw⟩, hD w x y (hi ▸ S.restricts_comp hw hxz)
      (hj ▸ S.restricts_comp hw hyz) hx hy⟩
  have hE' (z) (hz : S.bd z ∈ E) :
      ∃ w, S.Splits (.glue g (.homeo (.refl _))) w z ∧ S.bd w ∈ D := by
    obtain ⟨z', hz, w, hw, hw'⟩ := hz
    obtain ⟨w', h', hb⟩ := S.exists_splits _ hw hz
    exact ⟨w', h', hb ▸ hw'⟩
  exact ⟨_, Z, i, j, g, E, _, _, hi, hj, U.isSumMap_sum hij hE, U.isPushMap_push _ hE', rfl⟩

end Cover

section Fields

variable {X : Manifold (n + 1)} {C : Set (S.Field X.boundary)}

theorem isDiagram_of_bd_mem (B : Fin 0 ↪ Blob X) {x : S.Field X} (hx : S.bd x ∈ C)
    (v : ∀ b : Blob X, S.Field b.ball →₀ K) : U.IsDiagram C (entries B) x v :=
  ⟨⟨⟨X, .homeo (.refl _), x, S.restricts_id x, by simp⟩, hx⟩, fun t ht => by simp at ht⟩

/-- The boundary condition of a glued field. -/
theorem IsGluingMap.bd_mem {X' W : Manifold (n + 1)} {C' : Set (S.Field X'.boundary)}
    {D : Set (S.Field W.boundary)} {i : X → W} {i' : X' → W}
    {m : U.blobComplex C ⊗ U.blobComplex C' ⟶ U.blobComplex D} (hm : U.IsGluingMap i i' m)
    {x : S.Field X} {y : S.Field X'} {w : S.Field W} (hx : S.bd x ∈ C) (hy : S.bd y ∈ C')
    (hwx : S.Restricts i w x) (hwy : S.Restricts i' w y) : S.bd w ∈ D := by
  obtain ⟨A, w', hx', hy', -, -, hw, -⟩ := hm.exists_chain (zero_add 0)
    (isDiagram_of_bd_mem .ofIsEmpty hx 0) (isDiagram_of_bd_mem .ofIsEmpty hy 0)
  exact eq_of_restricts₂ hm.mem_or_mem hwx hwy hx' hy' ▸ hw.1.2

variable (U C) in
/-- A diagram without blobs has no labels. -/
theorem chain_eq_chain (B : Fin 0 ↪ Blob X) (x : S.Field X)
    (v : ∀ b : Blob X, S.Field b.ball →₀ K) :
    U.chain C B x v = U.chain C .ofIsEmpty x 0 := by
  obtain rfl := Subsingleton.elim B .ofIsEmpty
  exact congrArg (gen (U.labels C) .ofIsEmpty subset_rfl) (diagram_congr fun t ht => by simp at ht)

/-- Gluing a field. -/
theorem ofField_push {W : Manifold (n + 1)} {C' : Set (S.Field W.boundary)} {h : GluingSequence X W}
    (hC : ∀ x, S.bd x ∈ C → ∃ w, S.Splits h w x ∧ S.bd w ∈ C') {x : S.Field X} (hx : S.bd x ∈ C)
    {w : S.Field W} (hw : S.Splits h w x) : U.ofField C x ≫ U.push h hC = U.ofField C' w := by
  rw [ofField, StatementNotions.ChainPairing.unitHom_comp, ofField]
  refine congrArg _ ((U.push_chain h hC (isDiagram_of_bd_mem _ hx 0) hw).trans ?_)
  exact U.chain_eq_chain C' _ w _

/-- Gluing two fields. -/
theorem IsGluingMap.ofField {X' W : Manifold (n + 1)} {C' : Set (S.Field X'.boundary)}
    {D : Set (S.Field W.boundary)} {i : X → W} {i' : X' → W}
    {m : U.blobComplex C ⊗ U.blobComplex C' ⟶ U.blobComplex D} (hm : U.IsGluingMap i i' m)
    {x : S.Field X} {y : S.Field X'} {w : S.Field W} (hx : S.bd x ∈ C) (hy : S.bd y ∈ C')
    (hwx : S.Restricts i w x) (hwy : S.Restricts i' w y) :
    (λ_ _).inv ≫ (U.ofField C x ⊗ₘ U.ofField C' y) ≫ m = U.ofField D w := by
  have h := (StatementNotions.ChainPairing.unit_left_iff (U.chain C .ofIsEmpty x 0) m
    ((λ_ _).inv ≫ U.ofField C x ▷ _ ≫ m)).1 (by rw [Iso.hom_inv_id_assoc]; rfl) (n := 0)
  rw [tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc]
  refine (StatementNotions.ChainPairing.unitHom_comp _ _).trans (congrArg _ ((h _).symm.trans ?_))
  obtain ⟨A, w', hx', hy', -, -, -, h⟩ := hm.exists_chain (zero_add 0)
    (isDiagram_of_bd_mem .ofIsEmpty hx 0) (isDiagram_of_bd_mem .ofIsEmpty hy 0)
  rw [h, chain_eq_chain, eq_of_restricts₂ hm.mem_or_mem hx' hy' hwx hwy]

end Fields

end LocalRelations

end PLBlob
