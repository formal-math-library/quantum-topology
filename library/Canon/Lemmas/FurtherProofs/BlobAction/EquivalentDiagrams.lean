/-
Blob diagrams that agree modulo degenerate ones.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.RegionChains

/-!
# Equivalent blob diagrams

Modulo the degenerate diagrams, the fields and the labels of a blob diagram in a region only matter
up to local relations on the balls of the region, and a blob can be replaced by the ball around it.

## Main results

* `FurtherProofs.BlobAction.gen_sub_mem`: diagrams on balls of the region whose fields and labels
  are equivalent.
* `FurtherProofs.BlobAction.gen_sub_gen_mem`: replacing a blob by a ball of the region.
-/

open CategoryTheory Opposite Function PLBlob PLBlob.SystemOfFields PLBlob.LocalRelations
open scoped Classical

universe w

namespace PLBlob

variable {n k : ℕ} {S : SystemOfFields n} {X : Manifold (k + 1)}

namespace SystemOfFields.IsChange

variable {V Q : Finset (Blob X)} {a b : Blob X} {x y : S.Field X}

theorem bd_restrict (h : S.IsChange V x y) (hV : ∀ c ∈ V, Minimal (· ∈ Q) c) (hb : b ∈ Q)
    (hx : S.IsCut Q x) : S.bd (S.restrict b y) = S.bd (S.restrict b x) := by
  induction h with
  | refl => rfl
  | tail h' h ih =>
    obtain ⟨-, c, hc, e, rfl⟩ := h
    exact ((isCut h' hV hx).bd_restrict_replace (hV c hc) hb e).trans ih

/-- Changes in other blobs commute with replacing the restriction to a blob. -/
theorem replace (h : S.IsChange V x y) (hV : ∀ c ∈ V, Minimal (· ∈ Q) c) (ha : Minimal (· ∈ Q) a)
    (haV : a ∉ V) (hx : S.IsCut Q x) (e : S.Field a.ball) :
    S.IsChange V (S.replace a e x) (S.replace a e y) := by
  induction h with
  | refl => exact .refl
  | @tail y z h' h ih =>
    obtain ⟨-, c, hc, f, rfl⟩ := h
    have hy := isCut h' hV hx
    exact ih.tail ⟨(hy.replace ha e).mono fun b hb => (hV b hb).1, c, hc, f,
      hy.replace_comm ha (hV c hc) (fun h => haV (h ▸ hc)) e f⟩

/-- One of the changes can be made first. -/
theorem of_insert (h : S.IsChange (insert a V) x y) (hV : ∀ c ∈ insert a V, Minimal (· ∈ Q) c)
    (haV : a ∉ V) (hx : S.IsCut Q x) : S.IsChange V (S.replace a (S.restrict a y) x) y := by
  have ha := hV a (Finset.mem_insert_self a V)
  have hV' (c) (hc : c ∈ V) := hV c (Finset.mem_insert_of_mem hc)
  induction h with
  | refl =>
    rw [hx.replace_restrict_self ha]
    exact .refl
  | @tail y z h' h ih =>
    obtain ⟨hy', c, hc, f, rfl⟩ := h
    have hy := isCut h' hV hx
    rcases Finset.mem_insert.1 hc with rfl | hc
    · by_cases hf : S.bd (S.restrict c y) = S.bd f
      · rw [hy.restrict_replace_self ha hf]
        have := ih.replace hV' ha haV (hx.replace ha _) f
        rwa [hx.replace_replace ha ((bd_restrict h' hV ha.1 hx).symm.trans hf)] at this
      · rwa [hy.replace_of_ne ha.1 hf]
    · rw [hy.restrict_replace (hV' c hc) ha.1 fun h => haV (ha.eq_of_le (hV' c hc).1 h ▸ hc)]
      exact ih.tail ⟨hy'.mono (Finset.subset_insert a V), c, hc, f, rfl⟩

end SystemOfFields.IsChange

end PLBlob

namespace FurtherProofs.BlobAction

open SignedTuples (entries gen)

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {K : Type w} [CommRing K]
  {U : LocalRelations S K} {C : Set (S.Field X.boundary)} {r : Region S X} {D : Blob X} {m : ℕ}

theorem degenerateLabels_le_iSup (hD : D ∈ r.blobs) (Q : Finset (Blob X)) :
    degenerateLabels U C r D Q ≤ ⨆ D : r.blobs, degenerateLabels U C r D Q :=
  le_iSup (fun D : r.blobs => degenerateLabels U C r D Q) ⟨D, hD⟩

/-- Forgetting a ball of a degenerate diagram. -/
theorem gen_mem_degenerateChains (hD : D ∈ r.blobs) {B : Fin m ↪ Blob X}
    (hB : ∀ b ∈ entries B, ¬b ≤ D) {z : (U.labels C).obj (op (insert D (entries B)))}
    (hz : z ∈ degenerateLabels U C r D (insert D (entries B))) :
    gen (U.labels C) B (Finset.subset_insert _ _) z ∈ degenerateChains U C r m := by
  have hDB : D ∉ entries B := fun h => hB D h le_rfl
  have h1 : SignedTuples.boundary (U.labels C) m
      (gen (U.labels C) (addFirst B hDB) (entries_addFirst B hDB).le z) ∈
        degenerateChains U C r m :=
    d_mem_generated (gen_mem_chainsIn_of_eq (entries_addFirst B hDB)
      (degenerateLabels_le_iSup hD _ hz))
  obtain _ | m := m
  · rwa [SignedTuples.boundary_gen, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul,
      SignedTuples.gen_congr _ (forget_addFirst_zero hDB) _ (Finset.subset_insert _ _)] at h1
  · rw [boundary_addFirst] at h1
    refine (Submodule.sub_mem_iff_left _ (sum_mem fun i _ => Submodule.smul_mem _ _ ?_)).1 h1
    have hi : B i ∈ entries B := Finset.mem_map_of_mem B (Finset.mem_univ i)
    exact mem_generated (gen_mem_chainsIn _ (degenerateLabels_le_iSup hD _
      (res_mem_degenerateLabels _ (entries_addFirst_forget hDB i) (Finset.mem_insert_of_mem hi)
        (hB _ hi) hz)))

variable {Q : Finset (Blob X)} {x : S.Field X} {v : ∀ b : Blob X, S.Field b.ball →₀ K}

/-- Diagrams whose fields differ by a local relation on a ball without blobs. -/
theorem exists_res_eq_sub (hD : D ∈ r.blobs) (hQ : ∀ b ∈ Q, ¬b ≤ D) (h : r.IsInside Q x)
    (hx : U.IsDiagram C Q x v) {e : S.Field D.ball} (he : fieldSetoid U D (S.restrict D x) e) :
    ∃ z ∈ degenerateLabels U C r D (insert D Q),
      SignedTuples.res (U.labels C) (Finset.subset_insert D Q) z =
        config U C Q x v - config U C Q (S.replace D e x) v := by
  have hDQ : D ∉ Q := fun h => hQ D h le_rfl
  have hcut := h.isCut_insert hD
  have hmin : Minimal (· ∈ insert D Q) D := ⟨Finset.mem_insert_self D Q, fun b hb hbD =>
    (Finset.mem_insert.1 hb).elim Eq.ge fun hb => absurd hbD (hQ b hb)⟩
  let w := update v D (Finsupp.single (S.restrict D x) 1 - Finsupp.single e 1)
  have hwD : w D = Finsupp.single (S.restrict D x) 1 - Finsupp.single e 1 := update_self D _ v
  have hw (t) (ht : t ≠ D) : w t = v t := update_of_ne ht _ v
  have hx' : U.IsDiagram C (insert D Q) x w := by
    refine ⟨⟨hcut, hx.1.2⟩, fun t ht => ?_⟩
    rcases eq_or_ne t D with rfl | htD
    · exact hwD ▸ he.2
    · exact hw t htD ▸ hx.2 t (minimal_of_insert ht htD)
  refine ⟨config U C (insert D Q) x w, config_mem_degenerateLabels (h.insert_ball hD)
    (.inr ⟨Finset.mem_insert_self D Q, _, _, hwD⟩), ?_⟩
  have hs (f : S.Field D.ball) : ((Finsupp.single f (1 : K)).sum fun e c =>
      c • config U C Q (S.replace D e x) w) = config U C Q (S.replace D f x) v := by
    rw [Finsupp.sum_single_index (by rw [zero_smul]), one_smul]
    exact config_congr fun t ht => hw t (ne_of_mem_of_not_mem ht.1 hDQ)
  rw [res_config_sum hx' _ (Finset.erase_insert hDQ).symm (Finset.mem_insert_self D Q) hmin
    fun b hb hDb => h.not_le hD hDQ b hb.1 hDb.le, hwD,
    Finsupp.sum_sub_index (fun f c c' => sub_smul c c' _), hs, hs, hcut.replace_restrict_self hmin]

/-- Diagrams whose labels of a ball differ by differences of equivalent fields. -/
theorem config_sub_mem (hmin : Minimal (· ∈ Q) D) (h : r.IsInside Q x)
    (hx : U.IsDiagram C Q x v) {φ : S.Field D.ball → S.Field D.ball}
    (hφ : ∀ f, S.bd f = S.bd (S.restrict D x) → fieldSetoid U D f (φ f)) :
    (v D).mapDomain φ ∈ U.relOn D x ∧
      config U C Q x v - config U C Q x (update v D ((v D).mapDomain φ)) ∈
        degenerateLabels U C r D Q := by
  obtain ⟨g, hg⟩ := exists_linearMap hx hmin
  have hg' (u : U.relOn D x) : config U C Q x (update v D u.1) = g u := (hg u).symm
  have hv := hx.2 D hmin
  have h1 : v D - (v D).mapDomain φ ∈
      ((degenerateLabels U C r D Q).comap g).map (U.relOn D x).subtype := by
    have e : v D - (v D).mapDomain φ =
        ∑ f ∈ (v D).support, v D f • (Finsupp.single f 1 - Finsupp.single (φ f) 1) := by
      have h0 : v D = ∑ f ∈ (v D).support, Finsupp.single f (v D f) := (v D).sum_single.symm
      refine (congrArg (· - (v D).mapDomain φ) h0).trans
        ((Finset.sum_sub_distrib ..).symm.trans ?_)
      simp [smul_sub]
    rw [e]
    refine sum_mem fun f hf => Submodule.smul_mem _ _ ?_
    have hb := U.bd_eq_of_mem hv f hf
    have hf' : Finsupp.single f 1 - Finsupp.single (φ f) 1 ∈ U.relOn D x := by
      rw [LocalRelations.relOn, ← hb]
      exact (hφ f hb).2
    refine ⟨⟨_, hf'⟩, Submodule.mem_comap.2 ?_, rfl⟩
    rw [← hg']
    exact config_mem_degenerateLabels h (.inr ⟨hmin.1, _, _, update_self D _ v⟩)
  obtain ⟨u, hu, hu'⟩ := h1
  have h2 : (v D).mapDomain φ ∈ U.relOn D x := by
    rw [← sub_sub_cancel (v D) ((v D).mapDomain φ), ← hu']
    exact sub_mem hv u.2
  refine ⟨h2, ?_⟩
  have h3 : config U C Q x v = g ⟨v D, hv⟩ := by rw [← hg', update_eq_self]
  have h4 : u = ⟨v D, hv⟩ - ⟨_, h2⟩ := Subtype.ext hu'
  rw [h3, hg' ⟨_, h2⟩]
  exact (congrArg (· ∈ degenerateLabels U C r D Q) ((congrArg g h4).trans (map_sub g _ _))).mp hu

/-- Changing the field and the label on one ball of a region. -/
theorem gen_sub_replace_mem (hD : D ∈ r.blobs) {B : Fin m ↪ Blob X} (hB : entries B ⊆ r.blobs)
    (h : r.IsInside (entries B) x) (hx : U.IsDiagram C (entries B) x v)
    {φ : S.Field D.ball → S.Field D.ball}
    (hφ : ∀ f, S.bd f = S.bd (S.restrict D x) → fieldSetoid U D f (φ f)) :
    U.IsDiagram C (entries B) (S.replace D (φ (S.restrict D x)) x)
        (update v D ((v D).mapDomain φ)) ∧
      gen (U.labels C) B le_rfl (config U C (entries B) x v - config U C (entries B)
        (S.replace D (φ (S.restrict D x)) x) (update v D ((v D).mapDomain φ))) ∈
          degenerateChains U C r m := by
  have heq {b : Blob X} (hb : b ∈ entries B) (hbD : b ≤ D) : b = D :=
    r.isAntichain.eq (hB hb) hD hbD
  by_cases hDB : D ∈ entries B
  · have hmin : Minimal (· ∈ entries B) D := ⟨hDB, fun b hb hbD => (heq hb hbD).ge⟩
    obtain ⟨h1, h2⟩ := config_sub_mem hmin h hx hφ
    have hx' := hx.update h1
    refine ⟨hx'.replace hmin _, ?_⟩
    have h3 : config U C (entries B) (S.replace D (φ (S.restrict D x)) x)
        (update v D ((v D).mapDomain φ)) = config U C (entries B) x
          (update v D ((v D).mapDomain φ)) := diagram_replace hx' hmin _
    rw [h3]
    exact mem_generated (gen_mem_chainsIn _ ((SignedTuples.res_refl (U.labels C) _ _).symm ▸
      degenerateLabels_le_iSup hD _ h2))
  · have hQ (b) (hb : b ∈ entries B) : ¬b ≤ D := fun hbD => hDB (heq hb hbD ▸ hb)
    have hu (t) (ht : t ∈ entries B) : update v D ((v D).mapDomain φ) t = v t :=
      update_of_ne (ne_of_mem_of_not_mem ht hDB) _ _
    obtain ⟨z, hz, hz'⟩ := exists_res_eq_sub hD hQ h hx (hφ _ rfl)
    have hcut := h.isCut_insert hD
    have hmin : Minimal (· ∈ insert D (entries B)) D := ⟨Finset.mem_insert_self _ _, fun b hb hbD =>
      (Finset.mem_insert.1 hb).elim Eq.ge fun hb => absurd hbD (hQ b hb)⟩
    refine ⟨⟨⟨(hcut.replace hmin _).mono (Finset.subset_insert _ _),
      (bd_replace D (φ (S.restrict D x)) x).symm ▸ hx.1.2⟩, fun t ht => ?_⟩, ?_⟩
    · rw [U.relOn_replace hcut hmin (Finset.mem_insert_of_mem ht.1), hu t ht.1]
      exact hx.2 t ht
    · rw [config_congr fun t ht => hu t ht.1, ← hz', SignedTuples.gen_res]
      exact gen_mem_degenerateChains hD hQ hz

/-- **Equivalent diagrams.** Diagrams on balls of a region agree modulo degenerate ones if their
fields and labels on the balls are equivalent. -/
theorem gen_sub_mem {B : Fin m ↪ Blob X} (hB : entries B ⊆ r.blobs) {x' : S.Field X}
    (h : r.IsInside (entries B) x) (h' : r.IsInside (entries B) x')
    (hx : U.IsDiagram C (entries B) x v) {φ : ∀ D : Blob X, S.Field D.ball → S.Field D.ball}
    (hφ : ∀ D ∈ r.blobs, ∀ f, S.bd f = S.bd (S.restrict D r.field) → fieldSetoid U D f (φ D f))
    (hx' : ∀ D ∈ r.blobs, S.restrict D x' = φ D (S.restrict D x)) :
    gen (U.labels C) B le_rfl (config U C (entries B) x v - config U C (entries B) x'
      fun D => (v D).mapDomain (φ D)) ∈ degenerateChains U C r m := by
  have hmin (D) (hD : D ∈ r.blobs) : Minimal (· ∈ r.blobs) D :=
    ⟨hD, fun b hb hbD => (r.isAntichain.eq hb hD hbD).ge⟩
  have key (P : Finset (Blob X)) (hP : P ⊆ r.blobs) : ∀ x v, r.IsInside (entries B) x →
      U.IsDiagram C (entries B) x v → S.IsChange P x x' →
      (∀ D ∈ P, S.restrict D x' = φ D (S.restrict D x)) →
        gen (U.labels C) B le_rfl (config U C (entries B) x v - config U C (entries B) x'
          fun D => if D ∈ P then (v D).mapDomain (φ D) else v D) ∈ degenerateChains U C r m := by
    induction P using Finset.induction_on with
    | empty =>
      intro x v _ _ hxx' _
      obtain rfl := (Relation.reflTransGen_iff_eq fun y ⟨_, a, ha, _⟩ =>
        Finset.notMem_empty a ha).1 hxx'
      simp
    | insert D P hDP ih =>
      intro x v h hx hxx' hx'
      have hD := hP (Finset.mem_insert_self D P)
      have hP' := (Finset.subset_insert D P).trans hP
      have hcut := h.2.1.mono (Finset.subset_union_right : r.blobs ⊆ entries B ∪ r.blobs)
      have hbd := h.2.2.bd_restrict hmin hD hcut
      have hDx := hx' D (Finset.mem_insert_self D P)
      obtain ⟨h1, h2⟩ := gen_sub_replace_mem hD hB h hx fun f hf => hφ D hD f (hf.trans hbd.symm)
      have hmin' : Minimal (· ∈ insert D (entries B)) D :=
        ⟨Finset.mem_insert_self _ _, fun b hb hbD => (r.isAntichain.eq
          ((Finset.mem_insert.1 hb).elim (· ▸ hD) (hB ·)) hD hbD).ge⟩
      have h3 := ih hP' _ _
        (((h.insert_ball hD).replace hmin' _).mono (Finset.subset_insert _ _)) h1
        (hDx ▸ hxx'.of_insert (fun c hc => hmin c (hP hc)) hDP hcut) fun D' hD' => by
          rw [hcut.restrict_replace (hmin D hD) (hP' hD') fun hDD' => hDP
            (r.isAntichain.eq hD (hP' hD') hDD' ▸ hD')]
          exact hx' D' (Finset.mem_insert_of_mem hD')
      have e : (fun D' => if D' ∈ insert D P then (v D').mapDomain (φ D') else v D') =
          fun D' => if D' ∈ P then (update v D ((v D).mapDomain (φ D)) D').mapDomain (φ D')
            else update v D ((v D).mapDomain (φ D)) D' := by
        funext D'
        rcases eq_or_ne D' D with rfl | hne
        · rw [if_pos (Finset.mem_insert_self D' P), if_neg hDP, update_self]
        · simp [hne]
      have h4 := add_mem h2 h3
      rwa [← map_add, sub_add_sub_cancel, ← e] at h4
  have h1 := key r.blobs subset_rfl x v h hx
    (h.2.2.trans (h'.2.2.symm r.isAntichain)) hx'
  rwa [config_congr fun t ht => if_pos (hB ht.1)] at h1

/-- A blob inside a ball of a region can be replaced by the ball. -/
theorem gen_sub_gen_mem (hD : D ∈ r.blobs) {b : Blob X} (hbD : b < D) {B : Fin m ↪ Blob X}
    (hDB : D ∉ entries B) (hbB : b ∉ entries B) (hQ : Q = insert b (entries (addFirst B hDB)))
    (h₁ : entries (addFirst B hDB) ⊆ Q) (h₂ : entries (addFirst B hbB) ⊆ Q)
    {z : (U.labels C).obj (op Q)} (hz : z ∈ labelsIn U C r Q) :
    gen (U.labels C) (addFirst B hDB) h₁ z - gen (U.labels C) (addFirst B hbB) h₂ z ∈
      degenerateChains U C r (m + 1) := by
  subst hQ
  have hb : b ∉ entries (addFirst B hDB) := by
    rw [entries_addFirst, Finset.mem_insert]
    exact fun h => h.elim hbD.ne hbB
  have hle {P : Finset (Blob X)} (hb : b ∈ P) (hD' : D ∈ P) :
      labelsIn U C r P ≤ ⨆ D : r.blobs, degenerateLabels U C r D P :=
    labelsIn_induction fun x v h _ => config_mem_iSup hD h (.inl
      ⟨b, hb, D, hD', hbD.ne, hbD.le, le_rfl⟩)
  have hDQ : D ∈ entries (addFirst B hDB) := by
    rw [entries_addFirst]
    exact Finset.mem_insert_self D _
  have h1 : SignedTuples.boundary (U.labels C) (m + 1) (gen (U.labels C) (addFirst _ hb)
      (entries_addFirst _ hb).le z) ∈ degenerateChains U C r (m + 1) :=
    d_mem_generated (gen_mem_chainsIn_of_eq (entries_addFirst _ hb)
      (hle (Finset.mem_insert_self b _) (Finset.mem_insert_of_mem hDQ) hz))
  rw [boundary_addFirst, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul, ← sub_sub] at h1
  have e : addFirst (SignedTuples.forget (addFirst B hDB) 0) (notMem_entries_forget hb 0) =
      addFirst B hbB := DFunLike.ext _ _ fun i => by refine Fin.cases ?_ (fun i => ?_) i <;> simp
  rw [SignedTuples.gen_congr _ e _ h₂] at h1
  refine (Submodule.sub_mem_iff_left _ (sum_mem fun i _ => Submodule.smul_mem _ _
    (mem_generated (gen_mem_chainsIn _ ?_)))).1 h1
  refine hle ?_ ?_ ((isCollapse r).res_mem _ _ hz)
  · rw [entries_addFirst]
    exact Finset.mem_insert_self b _
  · have hi : addFirst B hDB i.succ ≠ D := fun h =>
      hDB (h ▸ Finset.mem_map_of_mem B (Finset.mem_univ i))
    rw [entries_addFirst_forget hb]
    exact Finset.mem_erase.2 ⟨hi.symm, Finset.mem_insert_of_mem hDQ⟩

end FurtherProofs.BlobAction
